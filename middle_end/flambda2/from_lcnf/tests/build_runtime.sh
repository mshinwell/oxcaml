#!/bin/sh

# OxCaml
# Jane Street
#
# MIT License
#
# Copyright (c) 2026 Jane Street Group LLC
# opensource-contacts@janestreet.com
#
# Permission is hereby granted, free of charge, to any person obtaining a
# copy of this software and associated documentation files (the "Software"),
# to deal in the Software without restriction, including without limitation
# the rights to use, copy, modify, merge, publish, distribute, sublicense,
# and/or sell copies of the Software, and to permit persons to whom the
# Software is furnished to do so, subject to the following conditions:
#
# The above copyright notice and this permission notice shall be included
# in all copies or substantial portions of the Software.
#
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL
# THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
# FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
# DEALINGS IN THE SOFTWARE.

# Compiles the Unix library and the Lean runtime with the boot compiler,
# which has no Unix library of its own (dune builds it in the main context
# only), into DIR: unix.cmxa, libunix_stubs.a, lean_runtime.cmxa and their
# interfaces. Programs are then linked with
#   ocamlopt -I DIR unix.cmxa lean_runtime.cmxa ...
#
# Usage: build_runtime.sh OXCAML_ROOT DIR [RUNTIME_SOURCE_DIR]
# (after "make boot-compiler" in OXCAML_ROOT; the runtime sources default to
# OXCAML_ROOT/otherlibs/lean_runtime)

set -eu

root=$1
dir=$2
runtime=${3:-$root/otherlibs/lean_runtime}
unix=$root/otherlibs/unix

ocamlopt="$root/_build/_bootinstall/bin/ocamlopt -nostdlib \
  -I $root/_build/default/stdlib/build -I $root/_build/default/runtime"
cc=${CC:-cc}

mkdir -p "$dir"
cd "$dir"

# The C stubs are those that otherlibs/unix/dune lists.
stubs=$(awk '/foreign_stubs/ { f = 1; next }
  f && /^ *\)$/ { exit }
  f { print $1 }' "$unix/dune")
objects=
for stub in $stubs; do
  $cc -c -O2 -fno-strict-aliasing -fwrapv -D_FILE_OFFSET_BITS=64 \
    -I "$root/runtime" -I "$unix" -o "$stub.o" "$unix/$stub.c"
  objects="$objects $stub.o"
done
ar rc libunix_stubs.a $objects
ranlib libunix_stubs.a

cp "$unix/unix.mli" "$unix/unix.ml" .
$ocamlopt -c -g unix.mli
$ocamlopt -c -g unix.ml
$ocamlopt -a -o unix.cmxa unix.cmx -cclib -lunix_stubs

cp "$runtime"/*.ml "$runtime"/*.mli .
for f in lean_nat.ml lean_io.ml lean_array.ml lean_runtime.ml lean.mli \
  lean.ml; do
  $ocamlopt -c -O3 "$f"
done
$ocamlopt -a -o lean_runtime.cmxa lean_nat.cmx lean_io.cmx lean_array.cmx \
  lean_runtime.cmx lean.cmx
