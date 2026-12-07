#!/usr/bin/env python3
"""Checkpointed frozen D3b feasibility experiment, separate benchmark and pilot draws.

Classification comes unchanged from develop.py. All outcomes remain in fixed
stratum denominators. A final interval is calculated only after every planned
sample has an outcome. Resume checks sources, binaries, configuration and keys.
"""
import argparse
from collections import Counter
import hashlib
import json
from multiprocessing import Pool
import os
from pathlib import Path
import subprocess
import sys
import time
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

STRATA = ('nonterm', 'flagsj', 'term')


def write_json(path, value):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + '.tmp')
    with tmp.open('w') as f:
        json.dump(value, f, indent=2)
        f.write('\n')
        f.flush()
        os.fsync(f.fileno())
    tmp.replace(path)


def read_rows(path, repair=False):
    """Only an unterminated final line may be removed on crash recovery."""
    path = Path(path)
    if not path.exists():
        return []
    rows, offset = [], 0
    with path.open('rb') as f:
        while line := f.readline():
            if not line.endswith(b'\n'):
                if not repair:
                    raise ValueError(f'unterminated final line: {path}')
                with path.open('r+b') as recover:
                    recover.truncate(offset)
                break
            rows.append(json.loads(line))
            offset = f.tell()
    return rows


def keys(rows):
    result = {(r['stratum'], r['seed']) for r in rows}
    if len(result) != len(rows):
        raise ValueError('duplicate sample key')
    return result


def jobs(seed, counts, offsets=None):
    if isinstance(seed, str):
        from jcsa.production_design import seed_id
        if (set(counts) != set(STRATA) or offsets is None or set(offsets) != set(STRATA) or
                any(type(x) is not int or x < 0 for x in (*counts.values(), *offsets.values()))):
            raise ValueError('named sample blocks require nonnegative counts and offsets for every stratum')
        for i in range(max(counts.values())):
            for s in STRATA:
                if i < counts[s]:
                    yield s, seed_id(seed, s, offsets[s] + i)
        return
    if offsets is not None:
        raise ValueError('offsets require a named sample domain')
    if any(n < 0 or n > 100000 for n in counts.values()):
        raise ValueError('counts outside disjoint seed ranges')
    for i in range(max(counts.values())):
        for j, s in enumerate(STRATA):
            if i < counts[s]:
                yield s, seed * 1000000 + j * 100000 + i


def freeze(root, config_path):
    """Copy immutable sources/binaries before drawing any experiment samples."""
    import shutil
    import platform
    source = Path(__file__).resolve().parents[2]
    root.mkdir(parents=True,exist_ok=False)
    destination=root/'frozen'
    for path in (source/'src').rglob('*'):
        if path.is_file() and (path.suffix in ('.py','.cpp','.h') or path.name=='Makefile'):
            out=destination/path.relative_to(source)
            out.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(path,out)
            out.chmod(0o444)
    (destination/'bin').mkdir()
    bins = {'chushogi-gen':'chushogi/chushogi-gen', 'chu-plan':'src/plan/cpp/chu-plan'}
    bins.update(json.loads(config_path.read_text()).get('binary_sources', {}))
    for name, relative in bins.items():
        path = source / relative
        shutil.copyfile(path,destination/'bin'/name)
        (destination/'bin'/name).chmod(0o555)
    shutil.copyfile(config_path,root/'config.json')
    (root/'config.json').chmod(0o444)
    files=[p for p in destination.rglob('*') if p.is_file()]+[root/'config.json']
    manifest=dict(commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=source,text=True).strip(),
                  engine_commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=source/'chushogi',text=True).strip(),
                  python=sys.version,platform=platform.platform(),created_unix=time.time(),
                  sha256={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
    write_json(root/'freeze.json',manifest)
    (root/'freeze.json').chmod(0o444)


def check_freeze(root):
    manifest = json.loads((root / 'freeze.json').read_text())
    for name, expected in manifest['sha256'].items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f'frozen file changed: {name}')
    return json.loads((root / 'config.json').read_text())


def configure(root):
    os.environ.update(CHU_ENGINE=str(root/'frozen/bin/chushogi-gen'),
                      CHU_ENGINE_JCSA=str(root/'frozen/bin/chushogi-gen'),
                      CHU_PLAN=str(root/'frozen/bin/chu-plan'),
                      PYTHONDONTWRITEBYTECODE='1', OMP_NUM_THREADS='1',
                      OPENBLAS_NUM_THREADS='1')
    if (root/'frozen/bin/jcsa-native-audit').is_file():
        os.environ.update(CHU_NATIVE_AUDIT=str(root/'frozen/bin/jcsa-native-audit'),
                          CHU_TWO_PIECE=str(root/'frozen/bin/jcsa-two-piece'))
        os.environ.pop('CHU_PLAN_MATE_REF', None)
    for name in ('CHU_PLAN_D13_ORIGINAL', 'CHU_PLAN_D13_READING_A'):
        os.environ.pop(name, None)


def sample(root, phase, config):
    from jcsa import full_pilot as fp
    directory = root/phase
    directory.mkdir(exist_ok=True)
    spec = config[phase]
    expected = set(jobs(**spec))
    path = directory/'targets.jsonl'
    rows = read_rows(path, repair=True)
    done = keys(rows)
    if not done <= expected:
        raise ValueError('unexpected target keys')
    if done == expected:
        marker=directory/'sample-complete.json'
        digest=hashlib.sha256(path.read_bytes()).hexdigest()
        if marker.exists() and json.loads(marker.read_text())['targets_sha256']!=digest:
            raise ValueError('sample target checksum changed')
        if not marker.exists():
            write_json(marker,dict(counts=spec['counts'],seed=spec['seed'],targets_sha256=digest,recovered_complete=True))
        return
    started = time.monotonic()
    print(f'{phase}: sampler initialization; {len(done)}/{len(expected)} already saved', flush=True)
    fp.init()
    populations={s: str(fp._ctx[s].total) for s in ('nonterm','term')}
    if config.get('expected_populations') and populations!=config['expected_populations']:
        raise ValueError('sampler population differs from exact registered counts')
    write_json(directory/'populations.json',populations)
    with path.open('a') as f:
        for s, seed in jobs(**spec):
            if (s,seed) in done:
                continue
            rec = fp.sample(s,seed)
            rec.update(development_source=phase, **config['classifier_options'])
            f.write(json.dumps(rec)+'\n')
            f.flush()
            done.add((s,seed))
            if len(done) % 25 == 0 or done == expected:
                os.fsync(f.fileno())
                write_json(directory/'sampling-progress.json', dict(saved=len(done), planned=len(expected), elapsed_seconds=time.monotonic()-started))
                print(f'{phase}: sampled {len(done)}/{len(expected)}, {time.monotonic()-started:.1f}s', flush=True)
    write_json(directory/'sample-complete.json',dict(counts=spec['counts'], seed=spec['seed'], targets_sha256=hashlib.sha256(path.read_bytes()).hexdigest(), elapsed_seconds=time.monotonic()-started))


def classify(root, phase, workers, config):
    from jcsa import develop
    directory = root/phase/('workers-'+str(workers) if phase=='benchmark' else 'classification')
    directory.mkdir(exist_ok=True)
    expected = set(jobs(**config[phase]))
    target_path=root/phase/'targets.jsonl'
    marker=json.loads((root/phase/'sample-complete.json').read_text())
    if hashlib.sha256(target_path.read_bytes()).hexdigest()!=marker['targets_sha256']:
        raise ValueError('sample target checksum changed')
    targets = read_rows(target_path)
    if keys(targets) != expected:
        raise ValueError('target set is incomplete')
    path = directory/'outcomes.jsonl'
    previous = read_rows(path,repair=True)
    done = keys(previous)
    if not done <= expected:
        raise ValueError('unexpected outcome keys')
    trace_dir = directory/('traces-'+str(time.time_ns()))
    trace_dir.mkdir()
    todo = [r for r in targets if (r['stratum'],r['seed']) not in done]
    counters = Counter((r['stratum'],r['outcome']) for r in previous)
    started = time.monotonic()
    print(f'{phase}: {workers} workers, {len(done)} complete, {len(todo)} remaining', flush=True)
    worker = develop.work
    if config.get('fresh_resolver'):
        from jcsa.fresh_resolver import work as worker
    with Pool(workers,initializer=develop.init,maxtasksperchild=100) as pool, path.open('a') as f:
        payload = [(r,config['budget_seconds'],config['tail_limit'],str(trace_dir)) for r in todo]
        for rec in pool.imap_unordered(worker,payload,chunksize=1):
            key = rec['stratum'],rec['seed']
            if key in done or key not in expected:
                raise ValueError('invalid returned sample key')
            done.add(key)
            counters[(rec['stratum'],rec['outcome'])] += 1
            f.write(json.dumps(rec)+'\n')
            f.flush()
            if len(done)%25==0 or done==expected:
                os.fsync(f.fileno())
                progress = dict(completed=len(done),planned=len(expected),workers=workers,
                                elapsed_seconds_this_attempt=time.monotonic()-started,
                                interim=True,counts={s:dict((o,counters[s,o]) for o in ('certified','unreachable','unresolved')) for s in STRATA})
                write_json(directory/'progress.json',progress)
                print(json.dumps(progress),flush=True)
    if done != expected:
        raise ValueError('missing outcomes')
    write_json(directory/'complete.json',dict(completed=len(done),workers=workers,elapsed_seconds_this_attempt=time.monotonic()-started,
                                            resumed_outcomes=len(previous),outcomes_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))


def measured(root, command, name):
    from jcsa.monitor_tree import snapshot
    metrics_path = root/(name+'.resources.json')
    start = time.monotonic()
    peak = observations = 0
    load_before = os.getloadavg()
    with (root/(name+'.log')).open('a') as log:
        p = subprocess.Popen(command,stdout=log,stderr=subprocess.STDOUT)
        while p.poll() is None:
            rows = snapshot()
            ids,old={p.pid},set()
            while ids!=old:
                old=ids.copy()
                ids.update(pid for pid,(pp,_) in rows.items() if pp in ids)
            peak=max(peak,sum(rows.get(pid,(0,0))[1] for pid in ids))
            observations+=1
            time.sleep(.2)
    metrics=dict(returncode=p.returncode, elapsed_seconds=time.monotonic()-start,
                 peak_tree_rss_bytes=peak, observations=observations,
                 load_before=load_before,load_after=os.getloadavg(),
                 scope='sampled concurrent summed RSS of entire child tree, including engine subprocesses; shared pages may be counted repeatedly, sub-0.2s spikes may be missed')
    # Attempts are preserved rather than overwriting a prior measurement on resume.
    write_json(root/(name+'.resources-'+str(time.time_ns())+'.json'),metrics)
    if not metrics_path.exists():
        write_json(metrics_path,metrics)
    if p.returncode:
        raise RuntimeError(f'{name} failed with exit {p.returncode}; inspect log')
    return metrics


def report(root, config):
    from jcsa.full_bracket import interval
    rows = read_rows(root/'pilot/classification/outcomes.jsonl')
    # Do not retain certificate move arrays in the statistical calculation.
    reduced=[{k:r[k] for k in ('stratum','seed','outcome')} for r in rows]
    from plan.allcp_bracket import K_JCSA_1,N_K
    if config.get('static_flag_population') and config['static_flag_population']!=dict(successes=K_JCSA_1,draws=N_K):
        raise ValueError('static inputs differ from frozen interval construction')
    result=interval(reduced,alpha=config.get('joint_alpha',.0027))
    for s in STRATA:
        values=[r['seconds'] for r in rows if r['stratum']==s]
        result.setdefault('runtime',{})[s]=dict(mean_seconds=sum(values)/len(values),max_seconds=max(values),total_worker_elapsed_seconds=sum(values))
    result.update(fixed_pilot_counts=config['pilot']['counts'],
                  scope='fixed feasibility pilot, not production; no optional stopping or pooling with benchmark/development draws',
                  next_step='Assess weighted unresolved floor, rounding-boundary margin and production costs before launching a precision run.')
    write_json(root/'pilot/final-summary.json',result)


def choose_workers(benchmarks, config, clean):
    alternatives=config['benchmark_workers']
    if len(alternatives)==2:
        # Preserve the original two-alternative experiment's decision rule.
        a,b=alternatives
        return b if clean and benchmarks[a]['elapsed_seconds']/benchmarks[b]['elapsed_seconds']>=config['minimum_speedup_for_more_workers'] and benchmarks[b]['peak_tree_rss_bytes']<config['memory_limit_bytes']*.75 else a
    if not clean:
        return min(alternatives)
    feasible=[w for w in alternatives if benchmarks[w]['peak_tree_rss_bytes']<config['memory_limit_bytes']*.75]
    if not feasible:
        raise ValueError('no benchmark worker count fits the frozen memory reserve')
    best=min(benchmarks[w]['elapsed_seconds'] for w in feasible)
    return min(w for w in feasible if benchmarks[w]['elapsed_seconds']<=best*config['minimum_speedup_for_more_workers'])


def orchestrate(root, config):
    script = str(Path(__file__).resolve())
    def command(phase,workers=None):
        cmd=[sys.executable,script,'--root',str(root),'--phase',phase]
        if workers:
            cmd+=['--workers',str(workers)]
        return cmd
    def stage(phase,name,workers=None):
        write_json(root/'status.json',dict(phase=phase,measurement=name,workers=workers,started_unix=time.time()))
        return measured(root,command(phase,workers),name)
    stage('sample-benchmark','sample-benchmark')
    benchmarks={}
    for workers in config['benchmark_workers']:
        marker=root/'benchmark'/('workers-'+str(workers))/'complete.json'
        if marker.exists():
            benchmarks[workers]=json.loads((root/f'benchmark-{workers}.resources.json').read_text())
        else:
            benchmarks[workers]=stage('classify-benchmark',f'benchmark-{workers}',workers)
    total=sum(config['benchmark']['counts'].values())
    clean=True
    for w in config['benchmark_workers']:
        completion=json.loads((root/'benchmark'/('workers-'+str(w))/'complete.json').read_text())
        if completion['resumed_outcomes'] or benchmarks[w]['returncode']:
            clean=False
    chosen=choose_workers(benchmarks,config,clean)
    write_json(root/'worker-selection.json',dict(workers=chosen,throughput_per_hour={w:total/benchmarks[w]['elapsed_seconds']*3600 for w in config['benchmark_workers']},benchmarks=benchmarks,
                                               clean_comparison=clean,rule='two alternatives: retain original speedup rule; otherwise smallest memory-feasible count within the frozen speed factor of fastest complete batch; unclean comparison uses smallest count'))
    stage('sample-pilot','sample-pilot')
    if not (root/'pilot/classification/complete.json').exists():
        stage('classify-pilot','pilot-classification',chosen)
    if config.get('fresh_resolver'):
        stage('audit-pilot','pilot-audit',chosen)
        from jcsa.fresh_validation import report as fresh_report
        fresh_report(root,config)
    else:
        report(root,config)
    write_json(root/'status.json',dict(phase='complete',finished_unix=time.time(),workers=chosen,production_started=False))
    print('Fixed pilot complete; final-summary.json ready. No production launched.',flush=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root',type=Path,required=True)
    ap.add_argument('--freeze-config',type=Path,help='create immutable experiment from this configuration, then exit')
    ap.add_argument('--phase',choices=('orchestrate','sample-benchmark','sample-pilot','classify-benchmark','classify-pilot','audit-pilot'),default='orchestrate')
    ap.add_argument('--workers',type=int)
    a=ap.parse_args()
    root=a.root.resolve()
    if a.freeze_config:
        freeze(root,a.freeze_config.resolve())
        print('Frozen experiment:',root,flush=True)
        return
    config=check_freeze(root)
    configure(root)
    if a.phase=='orchestrate':
        orchestrate(root,config)
    elif a.phase=='audit-pilot':
        from jcsa.fresh_validation import audit
        audit(root,config,a.workers)
    elif a.phase.startswith('sample-'):
        sample(root,a.phase.split('-')[1],config)
    else:
        if a.workers not in config['benchmark_workers']:
            raise ValueError('worker count outside frozen alternatives')
        classify(root,a.phase.split('-')[1],a.workers,config)


if __name__=='__main__':
    main()
