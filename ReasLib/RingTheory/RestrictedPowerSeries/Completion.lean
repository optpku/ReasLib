/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Polynomial.Quotient
public import ReasLib.RingTheory.RestrictedPowerSeries
public import ReasLib.RingTheory.AdicCompletion.Polynomial
public import ReasLib.RingTheory.Topology.Adic.Complete

/-! # Restricted power series and ideal-adic polynomial completion -/

@[expose] public section

open TopologicalRing
open TopologicalRing.Ideal

noncomputable section

universe u

namespace RestrictedPowerSeries

variable {A : Type u} [CommRing A] [TopologicalSpace A]

variable (ι : Type u) (I : Ideal A)

/-- The least power of an ideal of definition contained in a given open ideal. -/
private def powIndex (hI : IsIdealOfDefinition I) (J : OpenIdeal A) : ℕ :=
  by
    classical
    exact Nat.find (hI.2 (J.1 : Set A) (J.2.mem_nhds J.1.zero_mem))

/-- The least cofinal exponent gives containment in the specified open ideal. -/
private theorem powIndex_le (hI : IsIdealOfDefinition I) (J : OpenIdeal A) :
    I ^ powIndex I hI J ≤ J.1 :=
  by
    classical
    exact Nat.find_spec (hI.2 (J.1 : Set A) (J.2.mem_nhds J.1.zero_mem))

section Components

variable [IsTopologicalRing A] [IsLinearTopology A A]

end Components

omit [TopologicalSpace A] in
private theorem quotientPolynomial_symm_mk (J : Ideal A) (p : MvPolynomial ι A) :
    (MvPolynomial.quotientEquivQuotientMvPolynomial J).symm
        (Ideal.Quotient.mk (J.map MvPolynomial.C) p) =
      MvPolynomial.map (Ideal.Quotient.mk J) p := by
  rw [MvPolynomial.map_eq_eval₂Hom_C_comp]
  rfl

omit [TopologicalSpace A] in
private theorem quotientPolynomial_map_mk (J : Ideal A) (p : MvPolynomial ι A) :
    MvPolynomial.quotientEquivQuotientMvPolynomial J
        (MvPolynomial.map (Ideal.Quotient.mk J) p) =
      Ideal.Quotient.mk (J.map MvPolynomial.C) p := by
  apply (MvPolynomial.quotientEquivQuotientMvPolynomial J).symm.injective
  rw [AlgEquiv.symm_apply_apply, quotientPolynomial_symm_mk]

private theorem factor_eval_adic {R : Type u} [CommRing R] (J : Ideal R)
    {m n : ℕ} (hmn : m ≤ n) (F : AdicCompletion J R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ J n F) =
      AdicCompletion.evalₐ J m F := by
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn)
      (Ideal.quotientEquivAlgOfEq R (by simp : (J ^ n • ⊤ : Ideal R) = J ^ n) (F.val n)) =
    Ideal.quotientEquivAlgOfEq R (by simp : (J ^ m • ⊤ : Ideal R) = J ^ m) (F.val m)
  rw [← F.property hmn]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (F.val n)
  rw [← hp]
  rfl

omit [TopologicalSpace A] in
private theorem stageHom_compatible {m n : ℕ} (hmn : m ≤ n)
    (F : IAdicRestrictedPowerSeries ι I) :
    MvPolynomial.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn))
        (IAdicRestrictedPowerSeries.stageHom ι I n F) =
      IAdicRestrictedPowerSeries.stageHom ι I m F := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (I.map (MvPolynomial.C (σ := ι))) n F)
  have hm := factor_eval_adic (I.map (MvPolynomial.C (σ := ι))) hmn F
  rw [← hp] at hm
  change MvPolynomial.map (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn))
      ((MvPolynomial.quotientEquivQuotientMvPolynomial (I ^ n)).symm
        (Ideal.quotientEquivAlgOfEq A (Ideal.map_pow (MvPolynomial.C (σ := ι)) I n).symm
          (AdicCompletion.evalₐ (I.map (MvPolynomial.C (σ := ι))) n F))) =
    (MvPolynomial.quotientEquivQuotientMvPolynomial (I ^ m)).symm
      (Ideal.quotientEquivAlgOfEq A (Ideal.map_pow (MvPolynomial.C (σ := ι)) I m).symm
        (AdicCompletion.evalₐ (I.map (MvPolynomial.C (σ := ι))) m F))
  rw [← hp, ← hm, Ideal.Quotient.factor_mk, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientEquivAlgOfEq_mk, quotientPolynomial_symm_mk, quotientPolynomial_symm_mk,
    MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]

variable [IsAdicRing A]

omit [IsAdicRing A] in
/-- The cofinal component family of a completed polynomial is compatible. -/
private theorem ofAdic_compatible (hI : IsIdealOfDefinition I)
    (F : IAdicRestrictedPowerSeries ι I) :
    Compatible fun J : OpenIdeal A ↦
      MvPolynomial.map (Ideal.Quotient.factor (powIndex_le I hI J))
        (IAdicRestrictedPowerSeries.stageHom ι I (powIndex I hI J) F) := by
  intro J K hJK
  dsimp only
  let n := max (powIndex I hI J) (powIndex I hI K)
  have hJ := stageHom_compatible ι I
    (show powIndex I hI J ≤ n from le_max_left _ _) F
  have hK := stageHom_compatible ι I
    (show powIndex I hI K ≤ n from le_max_right _ _) F
  rw [← hJ, ← hK]
  simp only [MvPolynomial.map_map, Ideal.Quotient.factor_comp]

end RestrictedPowerSeries
