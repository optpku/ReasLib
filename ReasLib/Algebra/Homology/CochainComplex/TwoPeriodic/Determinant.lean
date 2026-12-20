/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Determinant

/-!
# Determinant of an exact two-periodic complex

The two canonical range--term--range short exact rows give determinant-line equivalences in
opposite tensor orders. Commuting the tensor factors between them produces the determinant-line
automorphism whose signed determinant is the invariant.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- The inclusion of `range d₁` followed by `d₀` restricted to its range is zero. -/
theorem range_d₁_comp_rangeRestrict_d₀
    (K : TwoPeriodicEndomorphism (ModuleCat.{v} R)) :
    ModuleCat.ofHom (LinearMap.range K.d₁.hom).subtype ≫
      ModuleCat.ofHom K.d₀.hom.rangeRestrict = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change K.d₀.hom x.1 = 0
  obtain ⟨y, hy⟩ := x.2
  rw [← hy]
  exact congrArg (fun f : K.X ⟶ K.X ↦ f.hom y) K.d₁_d₀

/-- The canonical range--term--range row associated to the differential `d₀`. -/
def d₀RangeSequence (K : TwoPeriodicEndomorphism (ModuleCat.{v} R)) :
    ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.range K.d₁.hom).subtype)
    (ModuleCat.ofHom K.d₀.hom.rangeRestrict)
    (range_d₁_comp_rangeRestrict_d₀ K)

/-- The inclusion of `range d₀` followed by `d₁` restricted to its range is zero. -/
theorem range_d₀_comp_rangeRestrict_d₁
    (K : TwoPeriodicEndomorphism (ModuleCat.{v} R)) :
    ModuleCat.ofHom (LinearMap.range K.d₀.hom).subtype ≫
      ModuleCat.ofHom K.d₁.hom.rangeRestrict = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change K.d₁.hom x.1 = 0
  obtain ⟨y, hy⟩ := x.2
  rw [← hy]
  exact congrArg (fun f : K.X ⟶ K.X ↦ f.hom y) K.d₀_d₁

/-- The canonical range--term--range row associated to the differential `d₁`. -/
def d₁RangeSequence (K : TwoPeriodicEndomorphism (ModuleCat.{v} R)) :
    ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.range K.d₀.hom).subtype)
    (ModuleCat.ofHom K.d₁.hom.rangeRestrict)
    (range_d₀_comp_rangeRestrict_d₁ K)

/-- The range of `d₀` has finite length when the underlying module does. -/
theorem range_d₀_isFiniteLength
    (K : TwoPeriodicEndomorphism (ModuleCat.{v} R))
    (hM : IsFiniteLength R K.X) : IsFiniteLength R (LinearMap.range K.d₀.hom) := by
  exact hM.of_injective (Submodule.injective_subtype _)

/-- The range of `d₁` has finite length when the underlying module does. -/
theorem range_d₁_isFiniteLength
    (K : TwoPeriodicEndomorphism (ModuleCat.{v} R))
    (hM : IsFiniteLength R K.X) : IsFiniteLength R (LinearMap.range K.d₁.hom) := by
  exact hM.of_injective (Submodule.injective_subtype _)

end CategoryTheory.TwoPeriodicEndomorphism
