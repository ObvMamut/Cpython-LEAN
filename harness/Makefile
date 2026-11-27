# M0 harness: calls Gay's _Py_dg_dtoa from a pinned CPython build.
# See docs/TESTING.md#harness and D-11 in docs/DECISIONS.md.
#
#   make -C harness cpython   fetch and build the baseline (once)
#   make -C harness           build the drivers
#   make -C harness check     run the M0 check against Python's own output
#   make -C harness mul-test  c/uscale_mul.h against a reference, both paths
#   make -C harness diff      c/uscale.c against _Py_dg_dtoa mode 0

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

.PHONY: all cpython check clean baseline-pinned mul-test mul-test-m32 diff

all: $(OUT)/pycheck

$(OUT)/pycheck: pycheck.c oracle.c inputs.c $(HDRS) | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ pycheck.c oracle.c inputs.c $(LIBPY) $(PY_LIBS)

$(OUT):
	mkdir -p $@

check: $(OUT)/pycheck
	$(OUT)/pycheck

# M3: the C under c/ (docs/TESTING.md). It is compiled on its own, with the
# project's strict flags, and without the Python headers.
CDIR        := $(ROOT)/c
USCALE_HDRS := $(CDIR)/uscale.h $(CDIR)/uscale_mul.h $(CDIR)/uscale_pow10.h
STRICT      := -std=c11 -Wall -Wextra -pedantic -Werror

$(OUT)/uscale.o: $(CDIR)/uscale.c $(USCALE_HDRS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -I$(CDIR) -c -o $@ $(CDIR)/uscale.c

$(OUT)/diffcheck: diffcheck.c oracle.c inputs.c $(HDRS) $(OUT)/uscale.o \
                  $(CDIR)/uscale.h | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) -I$(CDIR) $(CFLAGS) -o $@ diffcheck.c oracle.c inputs.c \
	    $(OUT)/uscale.o $(LIBPY) $(PY_LIBS)

diff: $(OUT)/diffcheck
	$(OUT)/diffcheck

# The multiply: the path this toolchain selects, then the forced portable one.
MUL_TEST_DEPS := $(ROOT)/tests/mul_test.c inputs.c inputs.h $(CDIR)/uscale_mul.h

$(OUT)/mul_test: $(MUL_TEST_DEPS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -I$(CDIR) -I. -o $@ $(ROOT)/tests/mul_test.c inputs.c -lm

$(OUT)/mul_test_portable: $(MUL_TEST_DEPS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -DUSCALE_PORTABLE_MUL -I$(CDIR) -I. -o $@ \
	    $(ROOT)/tests/mul_test.c inputs.c -lm

mul-test: $(OUT)/mul_test $(OUT)/mul_test_portable
	$(OUT)/mul_test
	$(OUT)/mul_test_portable

# A 32-bit build, where the portable path is the default. It needs a 32-bit
# libc and libgcc (gcc multilib), which not every machine has.
$(OUT)/mul_test_m32: $(MUL_TEST_DEPS) | $(OUT)
	$(CC) -m32 $(STRICT) $(CFLAGS) -I$(CDIR) -I. -o $@ $(ROOT)/tests/mul_test.c inputs.c -lm

mul-test-m32: $(OUT)/mul_test_m32
	$(OUT)/mul_test_m32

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
