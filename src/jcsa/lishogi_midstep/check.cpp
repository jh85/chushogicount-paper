#include "movegen.h"
#include "sfen.h"
#include "status.h"
#include "usi.h"

#include <algorithm>
#include <iostream>
#include <sstream>
#include <string>
using namespace chu;

static constexpr char initial[] =
    "lfcsgekgscfl/a1b1txot1b1a/mvrhdqndhrvm/pppppppppppp/3i4i3/12/12/"
    "3I4I3/PPPPPPPPPPPP/MVRHDNQDHRVM/A1B1TOXT1B1A/LFCSGKEGSCFL b - 1";

uint8_t canonical(uint8_t p) {
    if (!p) return 0;
    Role r = roleOf(p);
    if (r == Prince) r = King;
    if (r == LionP) r = Lion;
    if (r == QueenP) r = Queen;
    return makePiece(r, colorOf(p));
}

// Exercise both types of banned capture for both pieces, with/without a flag.
bool controls() {
    for (bool falcon : {true, false}) {
        std::string board = falcon ? "k11/12/12/12/6P5/12/12/5+h6/5N6/12/12/11K"
                                   : "k11/12/12/12/6P5/12/12/7+d4/6N5/12/12/11K";
        std::string mid = falcon ? "7h7i" : "5h6i";
        for (bool flagged : {true, false}) {
            Position p;
            if (!parseSfen(board + (flagged ? " w 6e 2" : " w - 2"), p)) return false;
            for (auto end : {falcon ? "7h" : "5h", "7j"}) {
                Move m;
                if (!parseUsiMove(mid + end, m) || isLegal(p,m) == flagged) return false;
            }
        }
    }
    return true;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    Position start;
    if (!parseSfen(initial, start) || !controls()) return 2;
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        std::string stratum, board, turn, flag, status, token;
        long seed;
        if (!(in >> stratum >> seed >> board >> turn >> flag >> status)) return 3;
        Position p = start, target;
        if (!parseSfen(board + " " + turn + " " + flag + " 1", target)) return 4;
        int plies = 0, flagged = 0, doubles = 0, falconEagle = 0, midLion = 0;
        std::string verdict = "ok";
        while (in >> token) {
            Move m;
            if (!parseUsiMove(token, m)) return 5;
            ++plies;
            if (p.lastLionCapture != kNoSquare) {
                ++flagged;
                if (m.mid != kNoSquare) {
                    ++doubles;
                    const Role mover = roleOf(p.at(m.from));
                    if (mover == Falcon || mover == Eagle) {
                        ++falconEagle;
                        const uint8_t victim = p.at(m.mid);
                        if (victim && colorOf(victim) != p.sideToMove && isLion(roleOf(victim))) ++midLion;
                    }
                }
                // All changes in the fixed engine require an active flag. Check every
                // actual reply to such a flag using the corrected legal move generator.
                if (!isLegal(p, m)) {
                    verdict = "illegal@" + std::to_string(plies) + ":" + token + ":" + toSfen(p);
                    break;
                }
            }
            p.apply(m);
        }
        if (verdict == "ok") {
            bool boardOk = std::equal(p.board.begin(), p.board.end(), target.board.begin(),
                [](uint8_t a, uint8_t b) { return canonical(a) == canonical(b); });
            if (!boardOk || p.sideToMove != target.sideToMove || p.lastLionCapture != target.lastLionCapture)
                verdict = "target-mismatch:" + toSfen(p);
            else if (gameEndName(evaluateStatus(p).end) != status)
                verdict = "status-mismatch:" + toSfen(p);
        }
        std::cout << stratum << '\t' << seed << '\t' << plies << '\t' << flagged << '\t'
            << doubles << '\t' << falconEagle << '\t' << midLion << '\t' << verdict << '\n';
    }
    return std::cin.eof() && std::cout ? 0 : 6;
}
