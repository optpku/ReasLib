/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Length

/-!
# Multiplicity of Two-Periodic Complexes

This file defines the integer-valued difference of the degree-zero and degree-one homology
lengths of a two-periodic complex and its specialization to a two-periodic endomorphism.
-/

@[expose] public section

universe u v

namespace CategoryTheory.CochainComplex

variable {R : Type u} [Ring R]

/-- The multiplicity of a two-periodic complex with finite-length homology is the length in
degree `0` minus the length in degree `1`. -/
noncomputable def multiplicity (K : CochainComplex (ModuleCat.{v} R) (ZMod 2))
    (h₀ : IsFiniteLength R (K.homology 0)) (h₁ : IsFiniteLength R (K.homology 1)) : ℤ :=
  ((Module.length R (K.homology 0)).toNat : ℤ) -
    ((Module.length R (K.homology 1)).toNat : ℤ)

end CategoryTheory.CochainComplex

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [Ring R]

end CategoryTheory.TwoPeriodicEndomorphism
