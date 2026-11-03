/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flatness.LocalCriterion
public import stacks_project.Chap10.Lemma_10_110_3.IdealCoordinate
public import stacks_project.Chap10.Lemma_10_110_3.KoszulFirstOrder
public import stacks_project.Chap10.Lemma_10_110_3.MinimalResolution
public import ReasLib.LinearAlgebra.QuotientByIdeal.Tensor

/-!
# Minimal-comparison support for Lemma 10.110.3

@stack 00OA
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

local notation "moduleSingle[" R "]" M =>
  CategoryTheory.Functor.obj (ChainComplex.single₀ (ModuleCat R)) (ModuleCat.of R M)

omit [IsNoetherianRing R] in
/-- Helper for Chap10 Lemma 10 110 3: an `R`-linear map to the residue field kills the
maximal-ideal multiple of any source module. -/
lemma linearMap_to_residueField_eq_zero_of_mem_maximal_smul_top
    {M : Type u} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] ResidueField R) {y : M}
    (hy : y ∈ maximalIdeal R • (⊤ : Submodule R M)) :
    f y = 0 := by
  -- Induct over the `𝔪`-linear-combination presentation and use that the residue action of
  -- every element of `𝔪` is zero.
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro r hr y _hy
    have hr0 : algebraMap R (ResidueField R) r = 0 := by
      simpa [IsLocalRing.ResidueField.algebraMap_eq] using
        (IsLocalRing.residue_eq_zero_iff (R := R) r).mpr hr
    calc
      f (r • y) = r • f y := map_smul f r y
      _ = (algebraMap R (ResidueField R) r) * f y := Algebra.smul_def r (f y)
      _ = 0 := by rw [hr0, zero_mul]
  · intro y z hy hz
    simp [hy, hz]

omit [IsNoetherianRing R] in
/-- Helper for Chap10 Lemma 10 110 3: in degree zero, vanishing in the residue field puts an
exterior-power element in the maximal-ideal multiple. -/
lemma exteriorPower_zero_mem_maximal_smul_top_of_quotient_eq_zero
    {E : Type u} [AddCommGroup E] [Module R E]
    {z : ⋀[R]^0 E}
    (hz : ((Ideal.Quotient.mkₐ R (maximalIdeal R)).toLinearMap)
      ((exteriorPower.zeroEquiv R E) z) = 0) :
    z ∈ maximalIdeal R • (⊤ : Submodule R (⋀[R]^0 E)) := by
  let r : R := (exteriorPower.zeroEquiv R E) z
  -- The degree-zero exterior-power equivalence identifies the kernel with `𝔪 ⊂ R`, then the
  -- element is written as an `𝔪`-multiple of the unit basis vector.
  have hr : r ∈ maximalIdeal R := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hz
  have hz_eq : z = r • (exteriorPower.zeroEquiv R E).symm (1 : R) := by
    rw [← LinearEquiv.map_smul]
    simp [r]
  rw [hz_eq]
  exact Submodule.smul_mem_smul hr trivial

end
