# Builds the experiment-B binaries (no commercial solvers needed).
# Same compiler flags as the repository's tests/runtime/bellman Makefiles.
CXX ?= g++
ROOT ?= ../../..

CXXFLAGS ?= -std=c++17 -O3 -DNDEBUG -g
CPPFLAGS += -I$(ROOT) -I.

REPO_SOURCES = \
  $(ROOT)/algorithms/mdp.cpp \
  $(ROOT)/algorithms/fast/bellman/bellman.cpp \
  $(ROOT)/algorithms/fast/kl/projection/project.cpp \
  $(ROOT)/algorithms/fast/burg/projection/project.cpp

REV_SOURCES = rev_projections.cpp outer_search.cpp

HEADERS = rev_projections.hpp outer_search.hpp

all: run_outer_bellman check_multipliers

run_outer_bellman: run_outer_bellman.cpp $(REV_SOURCES) $(REPO_SOURCES) $(HEADERS)
	$(CXX) $(CXXFLAGS) $(CPPFLAGS) run_outer_bellman.cpp $(REV_SOURCES) $(REPO_SOURCES) -o $@

check_multipliers: check_multipliers.cpp $(REV_SOURCES) $(REPO_SOURCES) $(HEADERS)
	$(CXX) $(CXXFLAGS) $(CPPFLAGS) check_multipliers.cpp $(REV_SOURCES) $(REPO_SOURCES) -o $@

clean:
	rm -f run_outer_bellman check_multipliers

.PHONY: all clean
