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

# The port of middle_end/flambda2/simplify/ to Rocq. Each ported file is
# compiled twice by Rocq, against the two implementations of the monad
# (monad/real: what the port means; monad/id: M A is A), and Rocq extracts
# the OCaml from the second build: direct style, by the extraction and its
# directives alone. ocamlformat formats it and OCaml checks its types against
# the compiler's compiled interfaces. This Makefile follows no file of the
# compiler. Read GUIDE.md.
#
#   make            everything below, one process at a time
#   make real       Rocq compiles everything against monad/real: the
#                   declarations, the ported files, the laws of the kit
#                   (monad/real/Kit_laws.v, Kit_exception_cases.v), the
#                   contracts (contracts/) and the first lemmas (proofs/)
#   make id         Rocq compiles everything against monad/id
#   make extract    extracted/DIR/foo.ml for every ported file
#   make check      the types of every extracted file, make given, make
#                   lines, make follows, make exceptions, make portgen,
#                   make letorder, make papp, make names and make named
#   make given      the OCaml text that the ported files give, against the
#                   compiler's files
#   make lines      the notes of lines of the ported files, against the
#                   compiler's files
#   make exceptions what a declared exception may carry
#   make letorder   no known form in which a call that let! binds runs in
#                   two orders in the two builds
#   make papp       the partial applications of functions of the ported
#                   files, against the definitions in extracted/
#   make names      no extracted file binds a name that a text of the kit
#                   or of decl/ writes without a module and that the file
#                   uses; its modules that are named like a unit
#   make named      the local functions of the compiler that are
#                   definitions of a module here: their marks, their
#                   names, and the table of README.md
#   make portgen    the ported files that tools/portgen writes (the list
#                   tools/portgen/FILES) are what the tool writes from the
#                   typed trees under CMI_ROOT; and the matched tuples of
#                   Simplify are those of tools/portgen/MATCHED-TUPLES.tsv
#   make shells     every shell script of the folder has `set -eu` before
#                   its first command
#   make follows    the first comment of each ported file names its donor
#                   and the text of the donor that the tree has; so does
#                   a note of each file of FOLLOWS_LINES
#   make table      PROGRESS.md
#   make list       the ported files and their donors
#   make clean
#
# NOT A PART OF make, and not a part of make check:
#   make list-of-record
#                   tools/listgen makes again the five generated files of
#                   against_model/ (two parts of the list of record, their
#                   two checks and the codes of the types) from the real
#                   build, under $(B)/listgen (or LISTGEN=DIR); run it
#                   after make; tools/gate.sh compares them with the
#                   committed files (its answer 15)
#   make against-model MODEL=ROOT
#                   Rocq compiles the files of against_model/, which say
#                   of ported functions what a Spec file of the model
#                   says must hold, and prints of each theorem its
#                   statement and what it rests on. ROOT is the root of a
#                   tree of this repository in which make -C rocq all has
#                   run (the model's compiled files, which are read)
#
# CMI_ROOT is the _build/default of a dune build of this repository (the
# compiled interfaces that the check reads). Without it the check says so
# and does nothing.

SHELL := /bin/bash
.SECONDARY:
.DELETE_ON_ERROR:

ROCQ ?= rocq
OCAMLC ?= ocamlc.opt
# Not OCAMLFORMAT: that name is of a variable of the environment that
# ocamlformat itself reads, for its options. Make would take its value for
# the name of the program. And the commands of this Makefile do not get that
# variable: the options are those of the .ocamlformat files alone.
OCAMLFMT ?= ocamlformat
unexport OCAMLFORMAT
PYTHON ?= python3
REPO_ROOT := ../../../..
CMI_ROOT ?= $(REPO_ROOT)/_build/default
SIMPLIFY := ../../simplify
B := _build
# For [make against-model] only: the root of a tree of this repository in
# which the model is built.
MODEL ?=

# The tools of Python write no compiled copy of themselves beside the
# sources (tools/__pycache__): what make leaves in the folder is under
# $(B)/, or is a tracked file that it makes again. tools/gate.sh asks it.
export PYTHONDONTWRITEBYTECODE := 1

# The declarations of what the port calls: after the compiler's interfaces
# (decl/README.md).
DECL := $(patsubst %.v,%,$(sort $(wildcard decl/*.v)))
# (the files themselves: a tool that reads them all has them all as
# prerequisites)
DECL_V := $(addsuffix .v,$(DECL))

# The abbreviations of modules that a file of the compiler makes itself
# ([module DE = Downwards_env]), as a library that the ported file imports
# (GUIDE.md, section 7).
ABBREV := $(patsubst %.v,%,$(sort $(wildcard abbrev/*/*.v)))

# THE TRANSCRIBED FILES. DIR/Foo_bar.v follows
# middle_end/flambda2/simplify/DIR/foo_bar.ml; [make list] prints the pairs.
SUBDIRS := env flow unboxing inlining lifting
PORTED := $(patsubst %.v,%,$(sort $(wildcard *.v \
  $(foreach d,$(SUBDIRS),$(d)/*.v))))

lc = $(shell echo '$(1)' | tr A-Z a-z)
reldir = $(patsubst ./%,%,$(dir $(1)))
donor = $(SIMPLIFY)/$(call reldir,$(1))$(call lc,$(notdir $(1))).ml
extracted = extracted/$(call reldir,$(1))$(call lc,$(notdir $(1))).ml
checked = $(B)/check/$(call reldir,$(1))$(call lc,$(notdir $(1))).status

# The contracts of the parameters (contracts/README.md) and the first
# lemmas about the ported files (proofs/README.md). Files of the real build
# only: the identity build never compiles them, and nothing of them is
# extracted.
CONTRACTS := $(patsubst %.v,%,$(sort $(wildcard contracts/*.v \
  contracts/ported/*.v contracts/ported/*/*.v)))
PROOFS := $(patsubst %.v,%,$(sort $(wildcard proofs/*.v proofs/*/*.v)))

SRC := $(addsuffix .v,$(DECL) $(ABBREV) $(PORTED))
REAL_V := $(B)/real/Port_monad.v $(B)/real/Kit_refuses.v \
  $(B)/real/Kit_laws.v $(B)/real/Kit_exception_cases.v \
  $(addprefix $(B)/real/,$(SRC)) \
  $(addprefix $(B)/real/,$(addsuffix .v,$(CONTRACTS) $(PROOFS)))
ID_V := $(B)/id/Port_monad.v $(addprefix $(B)/id/,$(SRC))
EXTRACTED := $(foreach p,$(PORTED),$(call extracted,$(p)))
CHECKED := $(foreach p,$(PORTED),$(call checked,$(p)))

.PHONY: all real id extract check given lines follows shells exceptions portgen letorder papp names named table comments list clean against-model list-of-record
all: shells real id extract check table comments

real: $(REAL_V:.v=.vo)
id: $(ID_V:.v=.vo)
extract: $(EXTRACTED)
check: shells given lines follows exceptions portgen letorder $(CHECKED) papp names named

list:
	@$(foreach p,$(PORTED),echo '$(p).v	$(call donor,$(p))	$(call extracted,$(p))';)

# ---- the two builds ---------------------------------------------------

# Each build is a copy of the sources beside its own Port_monad.v, so that
# the same text is compiled against each implementation.
$(B)/real/Port_monad.v: monad/real/Port_monad.v
	@mkdir -p $(dir $@) && cp $< $@
# What the types of the real monad must refuse.
$(B)/real/Kit_refuses.v: monad/real/Kit_refuses.v
	@mkdir -p $(dir $@) && cp $< $@
# The laws of the real monad, and the rules for a proof about a ported
# function.
$(B)/real/Kit_laws.v: monad/real/Kit_laws.v
	@mkdir -p $(dir $@) && cp $< $@
# How the exception cases of a match run, as tools/portgen writes them.
$(B)/real/Kit_exception_cases.v: monad/real/Kit_exception_cases.v
	@mkdir -p $(dir $@) && cp $< $@
$(B)/id/Port_monad.v: monad/id/Port_monad.v
	@mkdir -p $(dir $@) && cp $< $@
$(B)/real/%.v: %.v
	@mkdir -p $(dir $@) && cp $< $@
$(B)/id/%.v: %.v
	@mkdir -p $(dir $@) && cp $< $@

# What each file depends on, as Rocq says it, with the directory of the
# build before each name. A FAILURE OF [rocq dep] STOPS MAKE. So the
# recipe is three commands, each run only if the one before it ended well,
# and not a pipe (a pipe ends well when [rocq dep] fails and sed does
# not); the list has the name depend only when it is whole (until then it
# is depend.rocq and depend.tmp); and the lists are taken by [include],
# not [-include] (with [-include] make goes on without a list that could
# not be made, and says nothing). The nine targets that need no list
# (clean, list, given, lines, shells, exceptions, follows, portgen,
# letorder), each asked alone, do not ask for one.
$(B)/real/depend: $(REAL_V)
	@cd $(B)/real && $(ROCQ) dep -Q . SimplifyPort $(patsubst $(B)/real/%,%,$(REAL_V)) > depend.rocq \
	  && sed -E 's#(^| )([^ /][^ ]*)#\1$(B)/real/\2#g' depend.rocq > depend.tmp \
	  && mv depend.tmp depend
$(B)/id/depend: $(ID_V)
	@cd $(B)/id && $(ROCQ) dep -Q . SimplifyPort $(patsubst $(B)/id/%,%,$(ID_V)) > depend.rocq \
	  && sed -E 's#(^| )([^ /][^ ]*)#\1$(B)/id/\2#g' depend.rocq > depend.tmp \
	  && mv depend.tmp depend

ifneq ($(MAKECMDGOALS),clean)
ifneq ($(MAKECMDGOALS),list)
ifneq ($(MAKECMDGOALS),given)
ifneq ($(MAKECMDGOALS),lines)
ifneq ($(MAKECMDGOALS),shells)
ifneq ($(MAKECMDGOALS),exceptions)
ifneq ($(MAKECMDGOALS),follows)
ifneq ($(MAKECMDGOALS),portgen)
ifneq ($(MAKECMDGOALS),letorder)
include $(B)/real/depend
include $(B)/id/depend
endif
endif
endif
endif
endif
endif
endif
endif
endif

$(B)/real/%.vo: $(B)/real/%.v
	cd $(B)/real && $(ROCQ) compile -q -Q . SimplifyPort $*.v
$(B)/id/%.vo: $(B)/id/%.v
	cd $(B)/id && $(ROCQ) compile -q -Q . SimplifyPort $*.v

# ---- extraction and ocamlformat ---------------------------------------

# Rocq extracts the library DIR/Foo of the identity build. Flag 513: the
# erasure of what is logical (the fuel) and the inlining of a let that is
# used once (the temporaries of [let!]); every other optimisation of the
# extraction is off, and so is its automatic inlining. KeepSingleton: a
# record of one field stays a record (the payload of [Invalid { message }]).
# Before the extraction, tools/aliases.py gives the directives by which a
# name that the file reaches through an abbreviation of a module is printed
# with that abbreviation (GUIDE.md, section 7).
# When the declarations of the file's own module (decl/Foo.v) are loaded
# too, through what the file requires, Rocq names its output Foo0.ml: the
# rule gives it the name Foo.ml.
# THE PREREQUISITES ARE THE FILES THAT THE RECIPE READS. Rocq reads the
# compiled files that the file requires: they are the prerequisites of its
# .vo, by the list of [rocq dep] above. tools/aliases.py reads the ported
# file and the library of its abbreviations
# (abbrev/NAME/Port_abbreviations.v), which the file requires: they come
# with the .vo too. It also reads EVERY file decl/*.v, not only those that
# the file requires, and runtime/port_monad.ml: these are named here. (Not
# named: Rocq's own library, and the programs.)
$(B)/id/out/%.ml: $(B)/id/%.vo Makefile tools/aliases.py $(DECL_V) runtime/port_monad.ml
	@mkdir -p $(dir $@) $(dir $(B)/id/extract/$*)
	@rm -f $@ $(B)/id/out/$*0.ml
	@printf '%s\n' \
	  'From SimplifyPort Require Import Port_monad.' \
	  'Require SimplifyPort.$(subst /,.,$*).' > $(B)/id/extract/$*_extract.v
	@$(PYTHON) tools/aliases.py $*.v decl abbrev >> $(B)/id/extract/$*_extract.v
	@printf '%s\n' \
	  'Set Extraction Output Directory "out/$(patsubst %/,%,$(call reldir,$*))".' \
	  'Set Extraction Flag 513.' \
	  'Unset Extraction AutoInline.' \
	  'Set Extraction KeepSingleton.' \
	  'Extraction Library $(notdir $*).' >> $(B)/id/extract/$*_extract.v
	cd $(B)/id && $(ROCQ) compile -q -Q . SimplifyPort -w -extraction extract/$*_extract.v
	@[ -e $@ ] || mv $(B)/id/out/$*0.ml $@

# extracted/DIR/foo.ml: the header of the donor, a line that says where the
# file comes from, the OCaml text that the .v file carries verbatim, then
# what Rocq extracted, unchanged; formatted by ocamlformat with the options
# of extracted/.ocamlformat (a copy of middle_end/flambda2/.ocamlformat, so
# that an editor or dune formats these files in the same way). Before that,
# tools/lint.py: each temporary of [let!] is used once; and its other
# checks, the last of which (tools/papp.py) reads the two tables
# decl/ARITIES.tsv and decl/INDEX.tsv and every file decl/*.v.
# THE PREREQUISITES ARE THE FILES THAT THE RECIPE READS, so that a change
# of one of them alone makes the file again, and the lint runs: the ported
# file, its donor, what Rocq extracted, the three tools, the two tables,
# every file decl/*.v (the lint reads them all, not only those that the
# file requires) and extracted/.ocamlformat. The library of the file's
# abbreviations, which the lint reads too, comes with what Rocq
# extracted: the file requires it. NOT NAMED: the .ocamlformat files of
# the directories above this folder, which ocamlformat reads by itself (an
# option that extracted/.ocamlformat does not set could come from one of
# them), and the programs (python3, ocamlformat, the tools of the shell).
# A make that is not from nothing does not see a change of these;
# tools/gate.sh makes everything from nothing, and its check of the
# formatting calls ocamlformat itself.
define PORT_RULES
$(call extracted,$(1)): $(B)/id/out/$(1).ml $(1).v $(call donor,$(1)) tools/assemble.sh tools/lint.py tools/papp.py decl/ARITIES.tsv decl/INDEX.tsv $(DECL_V) extracted/.ocamlformat
	@mkdir -p $$(dir $$@)
	$(PYTHON) tools/lint.py $(1).v
	tools/assemble.sh $(1).v $(call donor,$(1)) $(B)/id/out/$(1).ml > $$@
	$(OCAMLFMT) --inplace $$@

$(call checked,$(1)): $(call extracted,$(1)) $(B)/check/port_monad.cmi $(B)/check/port_abbreviations.cmi tools/check.sh
	@mkdir -p $$(dir $$@)
	@CMI_ROOT='$(CMI_ROOT)' OCAMLC='$(OCAMLC)' RUNTIME='$(B)/check' tools/check.sh $(call extracted,$(1)) $(SIMPLIFY) $$@
endef
$(foreach p,$(PORTED),$(eval $(call PORT_RULES,$(p))))

# The OCaml that the extracted files call (runtime/port_monad.ml), and the
# empty module that some of them open (runtime/port_abbreviations.ml).
$(B)/check/port_%.cmi: runtime/port_%.ml tools/check.sh
	@mkdir -p $(B)/check
	@CMI_ROOT='$(CMI_ROOT)' OCAMLC='$(OCAMLC)' RUNTIME='$(B)/check' tools/check.sh --runtime $<

# The OCaml text that a ported file gives and Rocq copies without reading
# it (a block of OCaml, the strings of a directive of the extraction):
# each text is the lines of the compiler's file that the note before it
# names, or the setter of a record update, or the form of a type whose
# definition the file gives, or stands under a mark; a mark verbatim, type
# or update is an error if every text under it is checked so (a mark init,
# decl or unported may stay). tools/given.py says how, and what it does
# not establish. It reads decl/UPDATES.tsv and decl/DONOR-TOKENS.tsv, and
# nothing that Rocq or OCaml makes: [make given] alone does not ask Rocq
# for the dependencies of the files.
given:
	$(PYTHON) tools/given.py $(addsuffix .v,$(PORTED))

# The note of lines before each definition of a ported file, and before
# each clause [with f] of a Fixpoint: the lines
# where the compiler's file defines the thing of that name, which
# decl/DONOR-ITEMS.tsv has from the typed tree. tools/lines.py says how,
# which definitions it does not judge, and what it does not establish. It
# reads that table and decl/DONOR-TOKENS.tsv, and nothing that Rocq or
# OCaml makes: [make lines] alone does not ask Rocq for the dependencies
# of the files.
lines:
	$(PYTHON) tools/lines.py $(addsuffix .v,$(PORTED))

# The first comment of a ported file, and of the file of its abbreviations
# of modules, names the donor and the text of the donor that the file
# follows, by the name that Git gives that text. tools/follows.py compares
# both with the tree: a donor that has changed in any byte stops [make]
# until the change is carried over and the new name written. It reads
# nothing that Rocq or OCaml makes: [make follows] alone does not ask Rocq
# for the dependencies of the files.
#
# FOLLOWS_LINES: the files of the port that are NOT ported files and of
# which some definitions follow lines of a file of the tree, each as
# FILE.v=PATH, with PATH from the root of the repository. Such a file has
# a comment that begins, at the left margin,
# [(* Definitions of this file follow lines of PATH (Git blob ID)], and the
# tool compares PATH and the name of its text with the tree in the same
# way. It compares nothing else of such a file: which definitions follow
# which lines is said in the file, and read.
FOLLOWS_LINES := contracts/List.v=stdlib/list.ml
follows:
	$(PYTHON) tools/follows.py $(addsuffix .v,$(PORTED)) $(FOLLOWS_LINES)

# Every shell script of the folder begins with `set -eu`: the shell then
# stops it at a variable that is not set, and at a command that fails
# where the shell looks at the status of the command (not in a pipe, in a
# substitution or in a test: GUIDE.md, section 6). tools/shells.py says
# what a shell script is, and what the check does not say. It is the
# first target of [make], so a make stops there before Rocq compiles a file
# (make asks Rocq for the dependencies of the files before any target). It
# reads nothing that Rocq or OCaml makes: [make shells] alone does not ask
# Rocq for the dependencies of the files.
shells:
	$(PYTHON) tools/shells.py

# What a declared exception may carry. The real monad can raise, make a
# value of and handle an exception only if its argument has a type for
# which monad/real/Port_monad.v has an instance of the class Carried (unit,
# string): for another type Rocq refuses each use in the real build
# (monad/real/Kit_refuses.v), and a file that only declares the exception
# would pass. So each declaration of an exception in decl/ and in a ported
# file must be [Parameter E : exception T.] with T one of those types, and
# no such file may name the class (an instance made there would give the
# type a second way to be carried). tools/exceptions.py says how; it first
# tries itself on made-up texts. It reads the kit and the .v files, and
# nothing that Rocq or OCaml makes: [make exceptions] alone does not ask
# Rocq for the dependencies of the files.
exceptions:
	$(PYTHON) tools/exceptions.py --self-test
	$(PYTHON) tools/exceptions.py monad/real/Port_monad.v $(addsuffix .v,$(DECL) $(PORTED))

# The call that a [let!] binds runs, in the real build, where the [let!]
# is written, and in the extracted OCaml where its temporary is used: the
# extraction writes the call there. tools/letorder.py refuses, as words,
# the forms that it knows in which the two orders differ: something that
# runs between a [let!] and the use of its temporary, [let!]s that are not
# in the order in which OCaml evaluates their uses, a temporary in a place
# that OCaml evaluates late or in no fixed order. It does not show that the
# two orders are one. It first tries itself on made-up texts. Its head
# says each form and what it does not see (a use that the extraction
# erases, a function that it does not know to evaluate an argument late). It
# reads the .v files and nothing that Rocq or OCaml makes: [make letorder]
# alone does not ask Rocq for the dependencies of the files.
letorder:
	$(PYTHON) tools/letorder.py --self-test
	$(PYTHON) tools/letorder.py $(addsuffix .v,$(PORTED))

# A function that is given its first arguments only (pappN) runs nothing
# if its definition has more parameters. tools/lint.py checks that against
# the compiler's definitions (decl/ARITIES.tsv). For a function of a ported
# file the definition that is linked is the extracted one: this compares
# each such use with it; and each use of a function of the file itself,
# which the lint leaves to it, with the file's own extracted text; and
# each use of a function of the standard library, for which the table has
# no number, with the tree's own stdlib/. tools/papp.py says how.
papp: $(EXTRACTED)
	$(PYTHON) tools/papp.py --extracted $(addsuffix .v,$(PORTED))

# The OCaml text of a name of the kit or of decl/ is put at each use as it
# is, and OCaml reads it where it stands: a text that is one name without a
# module ([not], [max], [compare]) is the file's own variable or function
# if the file binds that name around the use, and a path ([List.rev]) is
# read in a module of the file that has the path's first name. Rocq does
# not see it. tools/names.py reads the extracted files as words, with the
# files of the folder that they open, and says what it checks and what it
# does not; it first tries its reading of OCaml on made-up texts.
names: $(EXTRACTED)
	$(PYTHON) tools/names.py --self-test
	$(PYTHON) tools/names.py $(addsuffix .v,$(PORTED))

# A local function of the compiler that is a definition of a module here
# has a name that the compiler has not (GUIDE.md, section 5, the kind
# named). tools/named.py reads the marks PORT-GAP(named) of the ported
# files, the compiler's files, the extracted files and the table of
# README.md, and says what it checks and what it does not; it first tries
# its reading on made-up texts.
named: $(EXTRACTED)
	$(PYTHON) tools/named.py --self-test
	$(PYTHON) tools/named.py $(addsuffix .v,$(PORTED))

# ---- the files that tools/portgen writes ------------------------------

# Some ported files are written by a program, tools/portgen, from the
# compiler's typed tree of their donor: tools/portgen/FILES lists them, and
# they are not edited by hand. tools/portgen/run.sh makes them again from
# the typed trees under CMI_ROOT, here into $(B)/portgen-out, and
# tools/portgen/compare.sh holds each against the file of the folder, by
# bytes; run.sh also holds the matched tuples of Simplify of which two parts
# are not at rest against their list (tools/portgen/MATCHED-TUPLES.tsv,
# which says why). Without typed trees under CMI_ROOT the rule says so and does
# nothing, as the check of the types does. tools/gate.sh asks the same of
# its build root (its answer 16). TO WRITE THE FILES OF THE LIST AGAIN IN
# THE FOLDER, after a change of the compiler or of the tool:
# tools/portgen/run.sh BUILD_ROOT.
portgen:
	@if [ ! -d '$(CMI_ROOT)/middle_end/flambda2/simplify/.flambda2_simplify.objs/byte' ]; then \
	  echo "portgen: no typed trees under CMI_ROOT=$(CMI_ROOT): the files of tools/portgen/FILES are not made again"; \
	else \
	  rm -rf $(B)/portgen-out && \
	  PORTGEN_OUT=$(B)/portgen-out tools/portgen/run.sh '$(CMI_ROOT)' && \
	  tools/portgen/compare.sh $(B)/portgen-out; \
	fi

# ---- the table --------------------------------------------------------

table: PROGRESS.md
PROGRESS.md: real id $(EXTRACTED) $(CHECKED) tools/progress.sh tools/portgen/FILES
	tools/progress.sh $(SIMPLIFY) $(B) > $@

# What each ported file carries over as text from the file that it follows:
# the leading notice and the comments (tools/comments.py).
comments:
	$(PYTHON) tools/comments.py $(SIMPLIFY)

clean:
	rm -rf $(B)

# ---- against the model -------------------------------------------------

# The files of against_model/ say of ported functions what a Spec file of
# the model (the other folders of middle_end/flambda2/rocq/) says must
# hold, and prove it (against_model/README.md). They need the model's
# compiled files, which this Makefile does not make: MODEL is the root of
# a tree of this repository in which [make -C rocq all] has run. SO THIS
# TARGET IS NOT A PART OF [make], of [make check] or of tools/gate.sh: the
# port's gate does not need the model. It needs the port's real build, and
# makes first what is missing or old of it. Rocq compiles the files of the
# folder under $(B)/against_model, and prints of each theorem its whole
# statement and what it rests on. tools/against_model.sh says how, and
# what it does not judge.
# Without MODEL make stops here, before it makes anything of the real
# build.
ifneq ($(filter against-model,$(MAKECMDGOALS)),)
ifeq ($(strip $(MODEL)),)
$(error make against-model MODEL=ROOT: say where the built model is (ROOT: the root of a tree of this repository in which make -C rocq all has run))
endif
endif
against-model: real
	ROCQ='$(ROCQ)' tools/against_model.sh '$(MODEL)' $(B)

# ---- the list of record ----------------------------------------------

# THE FIVE GENERATED FILES OF against_model/ (SimplifyCodesDecl.v,
# SimplifyDeclCallsSpec.v, SimplifyDeclCallsCheck.v,
# SimplifyTextValuesSpec.v, SimplifyTextValuesCheck.v), made again by the
# scripts of tools/listgen into $(LISTGEN), from the real build's copies of
# decl/, of monad/real/Port_monad.v and of the ported files, and from the
# tracked inputs of tools/listgen (the heads; the entries left out, which
# Rocq does not elaborate: the check files ask Rocq of each entry when
# make against-model compiles them). The recipe calls no Rocq; make may
# call rocq dep for its lists of dependencies (list-of-record is not one
# of the seven targets that ask for no list). NOT A PART OF make, nor of
# make check (not a prerequisite of all): run it after make (the real
# build must be there); tools/gate.sh runs it after the make and compares
# the five files by bytes with the committed ones (its answer 15). How
# the two lists of the entries left out are made again with Rocq: the
# head of tools/listgen/codes_list.py.
LISTGEN ?= $(B)/listgen
LG := tools/listgen
list-of-record:
	@test -d $(B)/real/decl || { echo "make list-of-record: run make first ($(B)/real/decl is not there)"; exit 2; }
	mkdir -p $(LISTGEN)
	$(PYTHON) -B $(LG)/listed_types.py $(B)/real/decl $(LISTGEN)/LISTED.txt
	$(PYTHON) -B $(LG)/gen_text_values.py $(B)/real $(LISTGEN)/raw-text.v $(LG)/head_values.txt
	$(PYTHON) -B $(LG)/gen_codes_decl.py $(B)/real/decl $(LISTGEN)/LISTED.txt \
	  $(LISTGEN)/SimplifyCodesDecl.v $(LISTGEN)/raw-text.v
	$(PYTHON) -B $(LG)/gen_calls.py $(B)/real/decl $(LISTGEN)/raw-decl.v $(LG)/head_calls.txt
	$(PYTHON) -B $(LG)/codes_list.py split $(LISTGEN)/raw-decl.v $(LISTGEN)/decl.json
	$(PYTHON) -B $(LG)/codes_list.py decisions $(LISTGEN)/decl.json \
	  $(LG)/left_out_decl.txt $(LISTGEN)/decisions-decl.txt
	$(PYTHON) -B $(LG)/codes_list.py write $(LISTGEN)/decl.json \
	  $(LISTGEN)/decisions-decl.txt $(LISTGEN)/SimplifyDeclCallsSpec.v \
	  $(LISTGEN)/SimplifyDeclCallsCheck.v $(LG)/decl-checkhead.v
	$(PYTHON) -B $(LG)/codes_list.py split $(LISTGEN)/raw-text.v $(LISTGEN)/text.json
	$(PYTHON) -B $(LG)/codes_list.py decisions $(LISTGEN)/text.json \
	  $(LG)/left_out_text.txt $(LISTGEN)/decisions-text.txt
	$(PYTHON) -B $(LG)/codes_list.py write $(LISTGEN)/text.json \
	  $(LISTGEN)/decisions-text.txt $(LISTGEN)/SimplifyTextValuesSpec.v \
	  $(LISTGEN)/SimplifyTextValuesCheck.v $(LG)/text-checkhead.v
