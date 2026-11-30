CC_GCC   ?= gcc
CC_CLANG ?= clang
CFLAGS   := -std=c99 -O2 -Wall -Wextra -Werror -pedantic

.PHONY: all clean test

all: build/sbir_micro_gcc.exe build/sbir_micro_clang.exe build/cbmc_harness_gcc.exe

build/sbir_micro_gcc.exe: sbir_micro.c sbir_micro_cli.c sbir_micro.h
	mkdir -p build
	$(CC_GCC) $(CFLAGS) sbir_micro.c sbir_micro_cli.c -o $@

build/sbir_micro_clang.exe: sbir_micro.c sbir_micro_cli.c sbir_micro.h
	mkdir -p build
	$(CC_CLANG) $(CFLAGS) sbir_micro.c sbir_micro_cli.c -o $@

build/cbmc_harness_gcc.exe: sbir_micro.c cbmc_harness.c sbir_micro.h
	mkdir -p build
	$(CC_GCC) $(CFLAGS) sbir_micro.c cbmc_harness.c -o $@

test: all
	./build/cbmc_harness_gcc.exe

clean:
	rm -rf build
