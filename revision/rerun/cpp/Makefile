# Experiments of the revised manuscript: driver (rerun) and tests (test_fast).
CXX ?= g++
ROOT ?= ../../..

CPLEX_ROOT ?= $(HOME)/CPLEX_Studio2211
MOSEK_ROOT ?= $(HOME)/mosek/11.1/tools/platform/linux64x86
GUROBI_HOME ?= $(HOME)/gurobi1300/linux64

CXXFLAGS ?= -std=c++17 -O3 -DNDEBUG -Wall -Wno-sign-compare -Wno-unused-variable \
  -Wno-ignored-attributes -I$(ROOT) -DIL_STD -DUSE_CPLEX
INCS = -I$(CPLEX_ROOT)/cplex/include -I$(CPLEX_ROOT)/concert/include \
  -I$(MOSEK_ROOT)/h -I$(GUROBI_HOME)/include
LDFLAGS = -L$(CPLEX_ROOT)/cplex/lib/x86-64_linux/static_pic \
  -L$(CPLEX_ROOT)/concert/lib/x86-64_linux/static_pic \
  -L$(MOSEK_ROOT)/bin -L$(GUROBI_HOME)/lib \
  -Wl,-rpath,$(MOSEK_ROOT)/bin -Wl,-rpath,$(GUROBI_HOME)/lib
LDLIBS = -lilocplex -lcplex -lconcert -lfusion64 -lmosek64 \
  -lgurobi_c++ -lgurobi130 -lpthread -ldl -lstdc++fs

FAST_SOURCES = \
  $(ROOT)/algorithms/mdp.cpp \
  $(ROOT)/algorithms/fast/profile/profile.cpp \
  $(ROOT)/algorithms/fast/l1/profile/profile.cpp \
  $(ROOT)/algorithms/fast/l1/projection/project.cpp \
  $(ROOT)/algorithms/fast/l2/profile/profile.cpp \
  $(ROOT)/algorithms/fast/kl/projection/certified.cpp \
  $(ROOT)/algorithms/fast/burg/projection/certified.cpp \
  $(ROOT)/algorithms/fast/bellman/exact.cpp \
  $(ROOT)/algorithms/fast/bellman/certified.cpp \
  $(ROOT)/algorithms/homotopy/bellman/bellman.cpp \
  $(ROOT)/algorithms/first_order/fom_vi.cpp

SOLVER_SOURCES = \
  $(ROOT)/algorithms/cplex/l1/bellman/bellman.cpp \
  $(ROOT)/algorithms/cplex/l2/bellman/bellman.cpp \
  $(ROOT)/algorithms/gurobi/l1/bellman/bellman.cpp \
  $(ROOT)/algorithms/gurobi/l2/bellman/bellman.cpp \
  $(ROOT)/algorithms/mosek/l1/bellman/bellman.cpp \
  $(ROOT)/algorithms/mosek/l2/bellman/bellman.cpp \
  $(ROOT)/algorithms/mosek/kl/bellman/bellman.cpp \
  $(ROOT)/algorithms/mosek/burg/bellman/bellman.cpp \
  $(ROOT)/algorithms/cplex/l1/projection/project.cpp \
  $(ROOT)/algorithms/cplex/l2/projection/project.cpp \
  $(ROOT)/algorithms/gurobi/l1/projection/project.cpp \
  $(ROOT)/algorithms/gurobi/l2/projection/project.cpp \
  $(ROOT)/algorithms/mosek/l1/projection/project.cpp \
  $(ROOT)/algorithms/mosek/l2/projection/project.cpp \
  $(ROOT)/algorithms/mosek/kl/projection/project.cpp \
  $(ROOT)/algorithms/mosek/burg/projection/project.cpp

OBJDIR = obj
FAST_OBJS = $(patsubst $(ROOT)/%.cpp,$(OBJDIR)/%.o,$(FAST_SOURCES))
SOLVER_OBJS = $(patsubst $(ROOT)/%.cpp,$(OBJDIR)/%.o,$(SOLVER_SOURCES))

all: rerun test_fast

$(OBJDIR)/%.o: $(ROOT)/%.cpp
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) $(INCS) -c $< -o $@

$(OBJDIR)/rerun.o: rerun.cpp
	@mkdir -p $(OBJDIR)
	$(CXX) $(CXXFLAGS) $(INCS) -c $< -o $@

$(OBJDIR)/test_fast.o: test_fast.cpp
	@mkdir -p $(OBJDIR)
	$(CXX) $(CXXFLAGS) $(INCS) -c $< -o $@

rerun: $(OBJDIR)/rerun.o $(FAST_OBJS) $(SOLVER_OBJS)
	$(CXX) $(CXXFLAGS) $^ $(LDFLAGS) $(LDLIBS) -o $@

test_fast: $(OBJDIR)/test_fast.o $(FAST_OBJS) $(SOLVER_OBJS)
	$(CXX) $(CXXFLAGS) $^ $(LDFLAGS) $(LDLIBS) -o $@

clean:
	rm -rf $(OBJDIR) rerun test_fast

.PHONY: all clean
