/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion

/-!
# Trivial dual-number lift of a ring deformation

The residue-fibre slice projection of `Def_P` and the trivial `k[ε]`-algebra
`P[ε] = DualNumber P`.
-/

@[expose] public section

open CategoryTheory Functor
open ArtinianLocalAlgCat
open TrivSqZeroExt

noncomputable section

universe u

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The coefficientwise ring map from dual numbers over a field to dual numbers over an
algebra over that field. -/
def dualNumberRingHom (P : Type u) [CommRing P] [Algebra k P] :
    (dualNumber Λ k).carrier →+* DualNumber P :=
  (DualNumber.lift ⟨(Algebra.ofId k (DualNumber P), DualNumber.eps),
    DualNumber.eps_mul_eps, fun _ ↦ DualNumber.commute_eps_left _⟩).toRingHom

/-- The coefficient ring map applies the algebra map to both coordinates. -/
theorem dualNumberRingHom_apply (P : Type u) [CommRing P] [Algebra k P]
    (x : (dualNumber Λ k).carrier) :
    dualNumberRingHom Λ k P x = ⟨algebraMap k P x.fst, algebraMap k P x.snd⟩ := by
  change inl (algebraMap k P x.fst) +
    inl (algebraMap k P x.snd) * DualNumber.eps = _
  ext <;> simp only [fst_add, fst_inl, fst_mul, DualNumber.fst_eps, mul_zero,
    add_zero, snd_add, snd_inl, DualNumber.snd_mul, DualNumber.snd_eps,
    mul_one, zero_add, fst_mk, snd_mk]

/-- `P[ε]` is a `k[ε]`-algebra via the coefficientwise algebra map. -/
instance instAlgebra_trivialDeformation (P : Type u) [CommRing P] [Algebra k P] :
    Algebra (dualNumber Λ k).carrier (DualNumber P) :=
  (dualNumberRingHom Λ k P).toAlgebra

end FlatAlgebraCat
