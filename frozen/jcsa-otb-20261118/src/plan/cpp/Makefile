# chu-plan: C++ port of the planner and retro-relaxation (src/plan/planner.py, relax.py).
# Links the reference engine's sources (chushogi/, read-only) unchanged.
CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra
ENG := ../../../chushogi/src
ENGSRC := $(ENG)/types.cpp $(ENG)/position.cpp $(ENG)/sfen.cpp $(ENG)/usi.cpp $(ENG)/movegen.cpp $(ENG)/status.cpp
SRC := core.cpp filegame.cpp eng.cpp planner.cpp relax.cpp mate.cpp main.cpp
HDR := core.h filegame.h eng.h planner.h relax.h mate.h pycompat.h
BIN ?= chu-plan

$(BIN): $(SRC) $(HDR) $(ENGSRC)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC) $(ENGSRC)

clean:
	rm -f $(BIN)

.PHONY: clean
