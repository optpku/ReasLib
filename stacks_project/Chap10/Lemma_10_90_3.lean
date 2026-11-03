/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Coherent.Operations
public import ReasLib.RingTheory.Coherent.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.90.3

@stack 05CW
-/

/-!
# Chapter 10 Compatibility Facade

Lemma 10.90.3 is represented by the neutral closure API for coherent modules.
-/

/- Lemma 10.90.3 (Tag 05CW): finite submodules of coherent modules are coherent; the shared
module also exposes the kernel, image, cokernel, equivalence, and short-exact closure APIs used
by its downstream applications. -/

@[stacks 05CW "short-exact source as kernel"]
#check @CategoryTheory.ShortComplex.ShortExact.sourceEquivKer
@[stacks 05CW "short-exact target as quotient"]
#check @CategoryTheory.ShortComplex.ShortExact.quotientRangeEquivTarget

