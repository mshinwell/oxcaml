#!/bin/bash
#******************************************************************************
#*                                  OxCaml                                    *
#* -------------------------------------------------------------------------- *
#*                               MIT License                                  *
#*                                                                            *
#* Copyright (c) 2026 Jane Street Group LLC                                   *
#* opensource-contacts@janestreet.com                                         *
#*                                                                            *
#* Permission is hereby granted, free of charge, to any person obtaining a    *
#* copy of this software and associated documentation files (the "Software"), *
#* to deal in the Software without restriction, including without limitation  *
#* the rights to use, copy, modify, merge, publish, distribute, sublicense,   *
#* and/or sell copies of the Software, and to permit persons to whom the      *
#* Software is furnished to do so, subject to the following conditions:       *
#*                                                                            *
#* The above copyright notice and this permission notice shall be included    *
#* in all copies or substantial portions of the Software.                     *
#*                                                                            *
#* THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR *
#* IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,   *
#* FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL    *
#* THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER *
#* LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING    *
#* FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER        *
#* DEALINGS IN THE SOFTWARE.                                                  *
#******************************************************************************

# Its scaffold is that of tools/declgen/build.sh; it copies
# tools/declgen/common.ml, blob.ml and src.ml at build time.

# build.sh : compiles the programs of tools/portgen (one process) into
# simplify_port/_build/portgen/; or into DIR, if PORTGEN_BUILD=DIR is in the
# environment (for a run that must make nothing in the folder, as that of
# tools/gate.sh; DIR is for this alone: the compiled files in it are removed
# first). They read typed trees with the compiler's own library
# (compiler-libs) of the OCaml that made the build whose typed trees are
# read: the OCaml of the PATH must be that one. This file follows no file of
# the compiler.
set -eu
H=$(cd $(dirname $0) && pwd)
D=${PORTGEN_BUILD:-$H/../../_build/portgen}
mkdir -p $D
for f in donor.ml reader.ml tables.ml rocq.ml port.ml portgen.ml order.ml \
  guard_test.ml scope.ml; do
  cp $H/$f $D/
done
# what the generator of decl/ shares: how a name of a typed tree is resolved,
# and the header of a file
cp $H/../declgen/common.ml $H/../declgen/blob.ml $H/../declgen/src.ml $D/
cd $D && rm -f *.cm* *.o
# (str: tools/declgen/src.ml needs it)
ocamlfind ocamlopt -package compiler-libs.common,str -linkpkg \
  common.ml blob.ml src.ml donor.ml reader.ml tables.ml rocq.ml port.ml portgen.ml \
  -o portgen
ocamlfind ocamlopt -package compiler-libs.common -linkpkg \
  common.ml order.ml -o order
# what each constructor and each field of a typed tree means, for
# tools/scope.py
ocamlfind ocamlopt -package compiler-libs.common -linkpkg scope.ml -o scope
# the small tests of the guard of comments and strings (rocq.ml)
ocamlfind ocamlopt -package compiler-libs.common -linkpkg \
  donor.ml rocq.ml guard_test.ml -o guard_test
./guard_test
