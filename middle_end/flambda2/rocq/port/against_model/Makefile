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

# Theorems about the model alone: the files of FILES, compiled by Rocq in
# the order of that list, one at a time, as the library
# SimplifyAgainstModel, with the flags of the model. They load no file of
# a port. Each file is a copy of a file of ../../simplify/against_model/
# (COPIES.tsv).
#
#   make        copies the files of FILES into _build/ and compiles them
#               there, in that order. Then it counts: the files compiled,
#               and the lines that begin "Theorem " in the files of FILES
#               whose names end in Proofs.v. It fails if the counts are not
#               121 files and 455 theorems in 60 Proofs files.
#   make clean  removes _build/.
#
# MODEL is the root of a tree of this repository in which the model is
# built (make -C rocq all, from the root of the tree); by default, this
# tree. Its flags are the lines -Q DIR NAME of
# MODEL/middle_end/flambda2/rocq/_CoqProject, with DIR read from that
# folder. A line of that list that is neither blank, nor a comment, nor of
# that form stops make. ROCQ names the program; by default, rocq.

SHELL := /bin/bash

ROCQ ?= rocq
REPO_ROOT := ../../../../..
MODEL ?= $(REPO_ROOT)
B := _build

EXPECTED_FILES := 121
EXPECTED_PROOFS_FILES := 60
EXPECTED_THEOREMS := 455

.PHONY: all clean

all:
	@set -euo pipefail; \
	model=$$(CDPATH= cd -- '$(MODEL)' && pwd -P); \
	rocq_dir=$$model/middle_end/flambda2/rocq; \
	project=$$rocq_dir/_CoqProject; \
	if [ ! -f "$$project" ]; then \
	  echo "against_model: $$project is not there: MODEL is not the root of a tree of this repository" >&2; \
	  exit 2; \
	fi; \
	flags=(); \
	while IFS= read -r line || [ -n "$$line" ]; do \
	  case "$$line" in \
	  '' | '#'*) ;; \
	  '-Q '*) \
	    read -r q dir name rest <<< "$$line"; \
	    if [ -z "$$dir" ] || [ -z "$$name" ] || [ -n "$$rest" ]; then \
	      echo "against_model: a line of $$project that is not -Q DIR NAME: $$line" >&2; \
	      exit 2; \
	    fi; \
	    flags+=(-Q "$$rocq_dir/$$dir" "$$name") ;; \
	  *) \
	    echo "against_model: a line of $$project that is not -Q DIR NAME: $$line" >&2; \
	    exit 2 ;; \
	  esac; \
	done < "$$project"; \
	mkdir -p $(B); \
	files=0; proofs=0; theorems=0; \
	while IFS= read -r v; do \
	  cp "$$v" $(B)/; \
	  echo "$(ROCQ) compile -q (the model's flags) -Q . SimplifyAgainstModel $$v"; \
	  ( cd $(B) && '$(ROCQ)' compile -q "$${flags[@]}" -Q . SimplifyAgainstModel "$$v" ); \
	  files=$$((files + 1)); \
	  case "$$v" in \
	  *Proofs.v) \
	    proofs=$$((proofs + 1)); \
	    theorems=$$((theorems + $$(grep -c '^Theorem ' "$$v" || true))) ;; \
	  esac; \
	done < FILES; \
	echo "against_model: $$files files compiled; $$theorems lines that begin \"Theorem \" in $$proofs Proofs files"; \
	if [ "$$files" != $(EXPECTED_FILES) ] || [ "$$proofs" != $(EXPECTED_PROOFS_FILES) ] \
	   || [ "$$theorems" != $(EXPECTED_THEOREMS) ]; then \
	  echo "against_model: the counts are not $(EXPECTED_FILES) files and $(EXPECTED_THEOREMS) theorems in $(EXPECTED_PROOFS_FILES) Proofs files" >&2; \
	  exit 1; \
	fi

clean:
	rm -rf $(B)
