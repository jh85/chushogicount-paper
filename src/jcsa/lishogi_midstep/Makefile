# Lishogi mid-step/target checker for the archived lishogi proof games.
# Links the corrected engine (ea6f874, fetched by `make corrected-engine`) unchanged.
CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra
ENG := ../../../out/engine-midstep/src
ENGSRC := $(ENG)/types.cpp $(ENG)/position.cpp $(ENG)/sfen.cpp $(ENG)/usi.cpp $(ENG)/movegen.cpp $(ENG)/status.cpp
BIN := ../../../out/bin/lishogi-midstep-check

$(BIN): check.cpp $(ENGSRC) $(wildcard $(ENG)/*.h)
	mkdir -p ../../../out/bin
	$(CXX) $(CXXFLAGS) -I$(ENG) -o $@ check.cpp $(ENGSRC)

.PHONY: all
all: $(BIN)
