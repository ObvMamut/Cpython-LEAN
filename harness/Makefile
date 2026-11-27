# M0 harness: calls Gay's _Py_dg_dtoa from a pinned CPython build.
# See docs/TESTING.md#harness and D-11 in docs/DECISIONS.md.
#
#   make -C harness cpython   fetch and build the baseline (once)
#   make -C harness           build the drivers
#   make -C harness check     run the M0 check against Python's own output

# The CPython baseline. docs/SPEC.md records the same commit; keep them equal.
CPYTHON_COMMIT := cb9d78f2b75bf2185c139c8fbd3d3c0bc03f693e
CPYTHON_URL    := https://github.com/python/cpython.git

ROOT := $(abspath $(dir $(lastword $(MAKEFILE_LIST)))..)
CPY  := $(ROOT)/build/cpython
OUT  := $(ROOT)/build/harness

# Lazily evaluated, so they read the CPython build once it exists.
LIBPY   = $(firstword $(wildcard $(CPY)/libpython3*.a))
PY_LIBS = $(shell sed -n -e 's/^LIBS=[[:space:]]*//p' -e 's/^LIBM=[[:space:]]*//p' $(CPY)/Makefile)

CFLAGS   ?= -O2 -g
CFLAGS   += -std=c11 -Wall -Wextra
CPPFLAGS += -DPy_BUILD_CORE -I$(CPY)/Include -I$(CPY)/Include/internal \
            -I$(CPY)/Include/internal/mimalloc -I$(CPY) \
            -DCPYTHON_BUILD_DIR='"$(CPY)"' -DCPYTHON_COMMIT='"$(CPYTHON_COMMIT)"'

HDRS := oracle.h inputs.h

.PHONY: all cpython check clean baseline-pinned

all: $(OUT)/pycheck

$(OUT)/pycheck: pycheck.c oracle.c inputs.c $(HDRS) | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ pycheck.c oracle.c inputs.c $(LIBPY) $(PY_LIBS)

$(OUT):
	mkdir -p $@

check: $(OUT)/pycheck
	$(OUT)/pycheck

# Refuse to build against a checkout that is not the pinned baseline.
baseline-pinned:
	@test -f $(CPY)/python || { echo "no CPython build: run 'make -C harness cpython'"; exit 1; }
	@test "$$(git -C $(CPY) rev-parse HEAD)" = "$(CPYTHON_COMMIT)" || \
	  { echo "build/cpython is not at $(CPYTHON_COMMIT)"; exit 1; }

cpython: $(CPY)/python

$(CPY)/configure:
	mkdir -p $(CPY)
	git -C $(CPY) init -q
	git -C $(CPY) fetch -q --depth 1 $(CPYTHON_URL) $(CPYTHON_COMMIT)
	git -C $(CPY) -c advice.detachedHead=false checkout -q FETCH_HEAD

# A plain release build, so dtoa.o gets CPython's production flags.
$(CPY)/python: $(CPY)/configure
	cd $(CPY) && ./configure -q
	$(MAKE) -C $(CPY) -j$$(nproc)

clean:
	rm -rf $(OUT)
