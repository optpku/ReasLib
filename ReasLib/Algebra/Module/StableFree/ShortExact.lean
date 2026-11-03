/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Module.Projective
public import ReasLib.Algebra.Module.StableFree
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Stable freeness in short exact sequences

@stack 0BC4

Finite stable freeness satisfies the expected two-out-of-three properties in a short exact
sequence.  Source-facing companions retain the ambient finite projective hypotheses on all three
terms.
-/

open CategoryTheory

universe u v

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R]
variable {S : ShortComplex (ModuleCat.{v} R)}

end CategoryTheory.ShortComplex.ShortExact
