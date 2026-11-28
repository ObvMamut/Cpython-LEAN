# M0 harness: calls Gay's _Py_dg_dtoa from a pinned CPython build.
# See docs/TESTING.md#harness and D-11 in docs/DECISIONS.md.
#
#   make -C harness cpython   fetch and build the baseline (once)
#   make -C harness           build the drivers
#   make -C harness check     run the M0 check against Python's own output
#   make -C harness mul-test  c/uscale_mul.h against a reference, both paths
#   make -C harness big-test  the exact path's division against a reference
#   make -C harness diff      c/uscale.c against _Py_dg_dtoa, modes 0, 2, 3,
#                             with both multiply paths
#   make -C harness twins     c/uscale.c against its Lean twins
#   make -C harness parse     c/uscale.c's parsing against _Py_dg_strtod,
#                             with both multiply paths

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

.PHONY: all cpython check clean baseline-pinned mul-test mul-test-m32 diff \
        big-test parse \
        bench core-bench-dtoa-patched \
        twins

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

# uscale.o uses the multiply this toolchain selects; uscale_portable.o forces
# the portable one (USCALE_PORTABLE_MUL). asserts stay on in both.
$(OUT)/uscale.o: $(CDIR)/uscale.c $(USCALE_HDRS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -I$(CDIR) -c -o $@ $(CDIR)/uscale.c

$(OUT)/uscale_portable.o: $(CDIR)/uscale.c $(USCALE_HDRS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -DUSCALE_PORTABLE_MUL -I$(CDIR) -c -o $@ \
	    $(CDIR)/uscale.c

DIFF_DEPS := diffcheck.c oracle.c inputs.c $(HDRS) $(USCALE_HDRS)

$(OUT)/diffcheck: $(DIFF_DEPS) $(OUT)/uscale.o | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) -I$(CDIR) $(CFLAGS) -o $@ diffcheck.c oracle.c inputs.c \
	    $(OUT)/uscale.o $(LIBPY) $(PY_LIBS)

$(OUT)/diffcheck_portable: $(DIFF_DEPS) $(OUT)/uscale_portable.o \
                           | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) -DUSCALE_PORTABLE_MUL -I$(CDIR) $(CFLAGS) -o $@ \
	    diffcheck.c oracle.c inputs.c $(OUT)/uscale_portable.o \
	    $(LIBPY) $(PY_LIBS)

# make -C harness diff DIFF_ARGS="--count 100000000 --subnormals 10000000"
DIFF_ARGS ?=
diff: $(OUT)/diffcheck $(OUT)/diffcheck_portable
	$(OUT)/diffcheck $(DIFF_ARGS)
	$(OUT)/diffcheck_portable $(DIFF_ARGS)

# Parsing (D-39): uscale_strtod_digits against Gay's _Py_dg_strtod.
#   make -C harness parse PARSE_ARGS="--count 10000000 --subnormals 1000000"
PARSE_DEPS := parsecheck.c oracle.c inputs.c $(HDRS) $(USCALE_HDRS)
PARSE_ARGS ?=

$(OUT)/parsecheck: $(PARSE_DEPS) $(OUT)/uscale.o | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) -I$(CDIR) $(CFLAGS) -o $@ parsecheck.c oracle.c \
	    inputs.c $(OUT)/uscale.o $(LIBPY) $(PY_LIBS)

$(OUT)/parsecheck_portable: $(PARSE_DEPS) $(OUT)/uscale_portable.o \
                            | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) -DUSCALE_PORTABLE_MUL -I$(CDIR) $(CFLAGS) -o $@ \
	    parsecheck.c oracle.c inputs.c $(OUT)/uscale_portable.o \
	    $(LIBPY) $(PY_LIBS)

parse: $(OUT)/parsecheck $(OUT)/parsecheck_portable
	$(OUT)/parsecheck $(PARSE_ARGS)
	$(OUT)/parsecheck_portable $(PARSE_ARGS)

# The C against the Lean twins themselves (docs/TESTING.md, "Lean versus
# C"). lean_twin_check includes c/uscale.c, to reach its static functions,
# and writes the cases with its own answers; tools/LeanTwinDump.lean, run by
# the Lean interpreter in a separate process, answers the same cases from
# the twins in lean/Uscale/Twins.lean; lean_twin_check then compares.
#   make -C harness twins TWIN_ARGS="--count 100000 --seed 1"
LAKE      ?= $(HOME)/.elan/bin/lake
TWIN_ARGS ?=
TWIN_DIR  := $(ROOT)/build/twins

$(OUT)/lean_twin_check: $(ROOT)/tests/lean_twin_check.c inputs.c inputs.h \
                        $(CDIR)/uscale.c $(USCALE_HDRS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -I$(CDIR) -I. -o $@ \
	    $(ROOT)/tests/lean_twin_check.c inputs.c -lm

twins: $(OUT)/lean_twin_check
	mkdir -p $(TWIN_DIR)
	$(OUT)/lean_twin_check --gen $(TWIN_ARGS) > $(TWIN_DIR)/c.txt
	cd $(ROOT)/lean && PATH=$(dir $(LAKE)):$$PATH $(LAKE) build -q Uscale.Twins
	cd $(ROOT)/lean && PATH=$(dir $(LAKE)):$$PATH $(LAKE) env lean --run \
	    ../tools/LeanTwinDump.lean $(TWIN_DIR)/c.txt > $(TWIN_DIR)/lean.txt
	$(OUT)/lean_twin_check --compare $(TWIN_DIR)/c.txt $(TWIN_DIR)/lean.txt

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

# The exact path's long division against a bit-by-bit reference (D-30).
$(OUT)/big_test: $(ROOT)/tests/big_test.c inputs.c inputs.h $(CDIR)/uscale.c \
                 $(USCALE_HDRS) | $(OUT)
	$(CC) $(STRICT) $(CFLAGS) -I$(CDIR) -I. -o $@ $(ROOT)/tests/big_test.c \
	    inputs.c -lm

big-test: $(OUT)/big_test
	$(OUT)/big_test

# A 32-bit build, where the portable path is the default. It needs a 32-bit
# libc and libgcc (gcc multilib), which not every machine has.
$(OUT)/mul_test_m32: $(MUL_TEST_DEPS) | $(OUT)
	$(CC) -m32 $(STRICT) $(CFLAGS) -I$(CDIR) -I. -o $@ $(ROOT)/tests/mul_test.c inputs.c -lm

mul-test-m32: $(OUT)/mul_test_m32
	$(OUT)/mul_test_m32

# The digit generation alone, in ns per call (bench/core_bench.c). The core
# is compiled with CPython's release flags (OPT and the flags configure
# adds), not with the harness's asserts. core_bench_dtoa times _Py_dg_dtoa
# from the baseline; core_bench_dtoa_patched from build/cpython-uscale, as
# tools/cpython_uscale.sh last built it.
#   make -C harness bench          then run build/harness/core_bench*
BENCH_CFLAGS := -std=c11 -DNDEBUG -g -O3 -fno-omit-frame-pointer \
                -mno-omit-leaf-frame-pointer -fno-strict-overflow \
                -fno-semantic-interposition -fvisibility=hidden
BENCH_SRC    := $(ROOT)/bench/core_bench.c
PATCHED      := $(ROOT)/build/cpython-uscale
LIBPY_PATCHED = $(firstword $(wildcard $(PATCHED)/libpython3*.a))

$(OUT)/core_bench: $(BENCH_SRC) inputs.c inputs.h $(CDIR)/uscale.c \
                   $(USCALE_HDRS) | $(OUT)
	$(CC) $(BENCH_CFLAGS) -I$(CDIR) -I. -o $@ $(BENCH_SRC) inputs.c \
	    $(CDIR)/uscale.c -lm

$(OUT)/core_bench_portable: $(BENCH_SRC) inputs.c inputs.h $(CDIR)/uscale.c \
                            $(USCALE_HDRS) | $(OUT)
	$(CC) $(BENCH_CFLAGS) -DUSCALE_PORTABLE_MUL -I$(CDIR) -I. -o $@ \
	    $(BENCH_SRC) inputs.c $(CDIR)/uscale.c -lm

$(OUT)/core_bench_dtoa: $(BENCH_SRC) oracle.c inputs.c $(HDRS) \
                        | baseline-pinned $(OUT)
	$(CC) $(CPPFLAGS) -DCORE_BENCH_DTOA $(BENCH_CFLAGS) -I. -o $@ \
	    $(BENCH_SRC) oracle.c inputs.c $(LIBPY) $(PY_LIBS)

# Not a file target on the patched library, so that it relinks every time:
# the library changes whenever cpython_uscale.sh rebuilds.
core-bench-dtoa-patched: $(BENCH_SRC) oracle.c inputs.c $(HDRS) | $(OUT)
	@test -n "$(LIBPY_PATCHED)" || { echo "no $(PATCHED): run tools/cpython_uscale.sh"; exit 1; }
	$(CC) $(CPPFLAGS) -DCORE_BENCH_DTOA $(BENCH_CFLAGS) -I. \
	    -o $(OUT)/core_bench_dtoa_patched $(BENCH_SRC) oracle.c inputs.c \
	    $(LIBPY_PATCHED) $(PY_LIBS)

bench: $(OUT)/core_bench $(OUT)/core_bench_portable $(OUT)/core_bench_dtoa \
       core-bench-dtoa-patched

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
