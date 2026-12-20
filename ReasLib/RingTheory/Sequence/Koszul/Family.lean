/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
public import ReasLib.RingTheory.Sequence.Koszul.Basic

/-!
# Finite-family Koszul complexes

This file presents the Koszul complex of a finite family through its canonical linear form on a
finite free module.

@stack 0623
@stack 0GZJ
-/

@[expose] public section

noncomputable section

universe u v

open Module

variable {R : Type u} [CommRing R]

/-- The linear form on the finite free module `ι → R` determined by a finite family `f`. -/
@[stacks 0623 "linear form associated to a finite family"]
abbrev koszulLinearForm {ι : Type v} [Finite ι] (f : ι → R) :
    (ι → R) →ₗ[R] R :=
  piEquiv ι R R f

namespace KoszulComplex

end KoszulComplex
