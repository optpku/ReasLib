/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The total variation norm of a signed measure

The total variation mass on the whole space is the sum of the masses of the
positive and negative Jordan parts. It is also the supremum of `s A - s Aᶜ`
over measurable sets `A`, attained by the positive set of any Hahn decomposition.

This mass defines an additive group norm on signed measures. The norm bounds
the absolute value of the signed measure of each measurable set.
-/

open Set

universe u

namespace MeasureTheory
namespace SignedMeasure

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A Hahn positive set bounds every measurable
difference `s A - s Aᶜ`. -/
private theorem diff_compl_le_of_hahn (s : SignedMeasure Ω) {P A : Set Ω}
    (hP : MeasurableSet P) (hA : MeasurableSet A)
    (hpos : 0 ≤[P] s) (hneg : s ≤[Pᶜ] 0) :
    s A - s Aᶜ ≤ s P - s Pᶜ := by
  -- Split both `A` and `P` into positive and negative pieces of the Hahn decomposition.
  have h_disj_PA : Disjoint (P ∩ A) (Pᶜ ∩ A) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.1 hx.1
  have h_disj_PAc : Disjoint (P ∩ Aᶜ) (Pᶜ ∩ Aᶜ) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.1 hx.1
  have h_disj_AP : Disjoint (A ∩ P) (Aᶜ ∩ P) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.1 hx.1
  have h_disj_APc : Disjoint (A ∩ Pᶜ) (Aᶜ ∩ Pᶜ) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.1 hx.1
  have h_union_A : (P ∩ A) ∪ (Pᶜ ∩ A) = A := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  have h_union_Ac : (P ∩ Aᶜ) ∪ (Pᶜ ∩ Aᶜ) = Aᶜ := by
    ext x
    by_cases hx : x ∈ P <;> simp [hx]
  have h_union_P : (A ∩ P) ∪ (Aᶜ ∩ P) = P := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have h_union_Pc : (A ∩ Pᶜ) ∪ (Aᶜ ∩ Pᶜ) = Pᶜ := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hA_split : s A = s (P ∩ A) + s (Pᶜ ∩ A) := by
    exact (congrArg (fun B ↦ s B) h_union_A.symm).trans
      (VectorMeasure.of_union h_disj_PA (hP.inter hA) (hP.compl.inter hA))
  have hAc_split : s Aᶜ = s (P ∩ Aᶜ) + s (Pᶜ ∩ Aᶜ) := by
    exact (congrArg (fun B ↦ s B) h_union_Ac.symm).trans
      (VectorMeasure.of_union h_disj_PAc (hP.inter hA.compl) (hP.compl.inter hA.compl))
  have hP_split_aux : s P = s (A ∩ P) + s (Aᶜ ∩ P) := by
    exact (congrArg (fun B ↦ s B) h_union_P.symm).trans
      (VectorMeasure.of_union h_disj_AP (hA.inter hP) (hA.compl.inter hP))
  have hP_split : s P = s (P ∩ A) + s (P ∩ Aᶜ) := by
    simpa [Set.inter_comm] using hP_split_aux
  have hPc_split_aux : s Pᶜ = s (A ∩ Pᶜ) + s (Aᶜ ∩ Pᶜ) := by
    exact (congrArg (fun B ↦ s B) h_union_Pc.symm).trans
      (VectorMeasure.of_union h_disj_APc (hA.inter hP.compl) (hA.compl.inter hP.compl))
  have hPc_split : s Pᶜ = s (Pᶜ ∩ A) + s (Pᶜ ∩ Aᶜ) := by
    simpa [Set.inter_comm] using hPc_split_aux
  -- The mixed term on `P` is nonnegative, while the mixed term on `Pᶜ` is nonpositive.
  have hPAc_nonneg : 0 ≤ s (P ∩ Aᶜ) := by
    exact s.nonneg_of_zero_le_restrict (s.zero_le_restrict_subset hP Set.inter_subset_left hpos)
  have hPcA_nonpos : s (Pᶜ ∩ A) ≤ 0 := by
    exact
      s.nonpos_of_restrict_le_zero
        (s.restrict_le_zero_subset hP.compl Set.inter_subset_left hneg)
  linarith

/-- The measurable values `s A - s Aᶜ` are bounded above. -/
private theorem measurable_diff_compl_bddAbove (s : SignedMeasure Ω) :
    BddAbove {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = s A - s Aᶜ} := by
  -- The Hahn set from the Jordan decomposition gives a uniform upper bound.
  obtain ⟨i, hi₁, hi₂, hi₃, -, -⟩ := s.toJordanDecomposition_spec
  refine ⟨s i - s iᶜ, ?_⟩
  intro r hr
  rcases hr with ⟨A, hA, rfl⟩
  exact diff_compl_le_of_hahn s hi₁ hA hi₂ hi₃

/-- The total variation mass is the supremum of `s A - s Aᶜ` over measurable sets. -/
-- Proof sketch: compare the supremum formula with a Hahn decomposition of `s`, show the Hahn
-- positive set realizes the supremum, and then identify the resulting value with `s.totalVariation`.
public theorem totalVariation_real_univ_eq_sSup (s : SignedMeasure Ω) :
    s.totalVariation.real univ =
      sSup {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = s A - s Aᶜ} := by
  let S : Set ℝ := {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = s A - s Aᶜ}
  obtain ⟨i, hi₁, hi₂, hi₃, hμ, hν⟩ := s.toJordanDecomposition_spec
  -- The Jordan Hahn set computes the total variation mass exactly.
  have h_tv : s.totalVariation.real univ = s i - s iᶜ := by
    rw [SignedMeasure.totalVariation,
      measureReal_add_apply (measure_ne_top s.toJordanDecomposition.posPart univ)
        (measure_ne_top s.toJordanDecomposition.negPart univ), hμ, hν,
      SignedMeasure.toMeasureOfZeroLE_real_apply _ hi₂ hi₁ MeasurableSet.univ,
      SignedMeasure.toMeasureOfLEZero_real_apply _ hi₃ hi₁.compl MeasurableSet.univ]
    simp [sub_eq_add_neg]
  have hS_nonempty : S.Nonempty := ⟨s i - s iᶜ, ⟨i, hi₁, rfl⟩⟩
  have hS_bddAbove : BddAbove S := measurable_diff_compl_bddAbove s
  refine le_antisymm ?_ ?_
  · rw [h_tv]
    exact le_csSup hS_bddAbove ⟨i, hi₁, rfl⟩
  · refine csSup_le hS_nonempty ?_
    intro r hr
    rcases hr with ⟨A, hA, rfl⟩
    rw [h_tv]
    exact diff_compl_le_of_hahn s hi₁ hA hi₂ hi₃

/-- The total variation mass can be computed from any Hahn decomposition. -/
-- The Hahn positive set attains the supremum of the measurable differences.
public theorem totalVariation_real_univ_eq_hahn (s : SignedMeasure Ω) {OmegaPos : Set Ω}
    (hOmegaPos : MeasurableSet OmegaPos) (hpos : 0 ≤[OmegaPos] s) (hneg : s ≤[OmegaPosᶜ] 0) :
    s.totalVariation.real univ = s OmegaPos - s OmegaPosᶜ := by
  have hS_nonempty :
      {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = s A - s Aᶜ}.Nonempty :=
    ⟨s OmegaPos - s OmegaPosᶜ, ⟨OmegaPos, hOmegaPos, rfl⟩⟩
  -- The chosen Hahn set both belongs to the supremum set and bounds it from above.
  refine le_antisymm ?_ ?_
  · rw [totalVariation_real_univ_eq_sSup]
    exact csSup_le hS_nonempty fun r hr ↦ by
      rcases hr with ⟨A, hA, rfl⟩
      exact diff_compl_le_of_hahn s hOmegaPos hA hpos hneg
  · rw [totalVariation_real_univ_eq_sSup]
    exact le_csSup (measurable_diff_compl_bddAbove s) ⟨OmegaPos, hOmegaPos, rfl⟩

/-- The total variation mass is the sum of the Jordan positive and negative masses. -/
-- Proof sketch: unfold `SignedMeasure.totalVariation`,
-- then use additivity of `Measure.real` on finite measures.
public theorem totalVariation_real_univ_eq_jordan (s : SignedMeasure Ω) :
    s.totalVariation.real univ =
      let j := s.toJordanDecomposition
      j.posPart.real univ + j.negPart.real univ := by
  -- This is the defining formula for `totalVariation`, evaluated at `univ`.
  exact measureReal_add_apply (measure_ne_top s.toJordanDecomposition.posPart univ)
    (measure_ne_top s.toJordanDecomposition.negPart univ)

/-- Every measurable difference `s A - s Aᶜ` is controlled by the
total variation mass. -/
private theorem le_totalVariation_real_univ_of_measurable (s : SignedMeasure Ω) {A : Set Ω}
    (hA : MeasurableSet A) : s A - s Aᶜ ≤ s.totalVariation.real univ := by
  -- The measurable value belongs to the supremum set from the previous theorem.
  rw [totalVariation_real_univ_eq_sSup]
  exact le_csSup (measurable_diff_compl_bddAbove s) ⟨A, hA, rfl⟩

/-- The total variation mass is subadditive. -/
-- Proof sketch: choose a Hahn decomposition for `s + t`, expand on its positive and negative
-- parts, and bound each term by the corresponding Hahn decomposition values for `s` and `t`.
private theorem totalVariation_real_univ_add_le (s t : SignedMeasure Ω) :
    (s + t).totalVariation.real univ ≤
      s.totalVariation.real univ + t.totalVariation.real univ := by
  -- Use a Hahn decomposition of `s + t`.
  obtain ⟨P, hP, hpos, hneg⟩ := (s + t).exists_compl_positive_negative
  calc
    (s + t).totalVariation.real univ = (s + t) P - (s + t) Pᶜ := by
      exact totalVariation_real_univ_eq_hahn (s + t) hP hpos hneg
    _ = (s P - s Pᶜ) + (t P - t Pᶜ) := by
      rw [_root_.add_apply, _root_.add_apply]
      ring
    _ ≤ s.totalVariation.real univ + t.totalVariation.real univ := by
      exact
        add_le_add (le_totalVariation_real_univ_of_measurable s hP)
          (le_totalVariation_real_univ_of_measurable t hP)

/-- Vanishing total variation forces a signed measure to be zero. -/
-- Proof sketch: convert the vanishing of `s.totalVariation.real univ` into vanishing of
-- `s.totalVariation univ`, use `SignedMeasure.null_of_totalVariation_zero` on all sets,
-- and conclude by extensionality.
private theorem eq_zero_of_totalVariation_real_univ_eq_zero (s : SignedMeasure Ω)
    (hs : s.totalVariation.real univ = 0) : s = 0 := by
  have hfin : s.totalVariation univ ≠ ⊤ := by
    rw [SignedMeasure.totalVariation, Measure.add_apply]
    exact ENNReal.add_ne_top.2
      ⟨measure_ne_top s.toJordanDecomposition.posPart univ,
        measure_ne_top s.toJordanDecomposition.negPart univ⟩
  have h_univ : s.totalVariation univ = 0 :=
    (measureReal_eq_zero_iff hfin).1 hs
  have htv : s.totalVariation = 0 := Measure.measure_univ_eq_zero.mp h_univ
  ext A hA
  have hA0 : s.totalVariation A = 0 := by simp [htv]
  simpa using s.null_of_totalVariation_zero hA0

/-- The total variation functional on signed measures, given equivalently by the
supremum formula, by any Hahn decomposition, and by the Jordan decomposition, defines an additive
group norm on `MeasureTheory.SignedMeasure Ω`. -/
@[expose] public noncomputable def totalVariationNorm (Ω : Type u) [MeasurableSpace Ω] :
    AddGroupNorm (SignedMeasure Ω) :=
  AddGroupNorm.mk
    (AddGroupSeminorm.mk
      (fun s ↦ s.totalVariation.real univ)
      (by simp [SignedMeasure.totalVariation_zero])
      (by exact totalVariation_real_univ_add_le)
      (by
        intro s
        simp [SignedMeasure.totalVariation_neg]))
    (by exact eq_zero_of_totalVariation_real_univ_eq_zero)

/-- The total variation norm of a signed measure is its real total variation mass on the
whole space. -/
public theorem totalVariationNorm_apply (s : SignedMeasure Ω) :
    totalVariationNorm Ω s = s.totalVariation.real univ := rfl

/-- The absolute value of a signed measure on a measurable set is bounded by
its total variation norm. -/
public theorem abs_apply_le_totalVariationNorm
    {A : Set Ω} (hA : MeasurableSet A)
    (s : SignedMeasure Ω) :
    |s A| ≤ SignedMeasure.totalVariationNorm Ω s := by
  -- Proof comment: evaluate the Jordan decomposition on `A` and compare with the total variation
  -- mass on `univ`.
  let j := s.toJordanDecomposition
  have hsA : s A = j.posPart.real A - j.negPart.real A := by
    simpa [j, JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_sub_apply hA] using
      (congrArg (fun t : SignedMeasure Ω ↦ t A)
        (SignedMeasure.toSignedMeasure_toJordanDecomposition s)).symm
  calc
    |s A| = |j.posPart.real A - j.negPart.real A| := by rw [hsA]
    _ ≤ j.posPart.real A + j.negPart.real A := by
      refine abs_sub_le_iff.2 ?_
      constructor <;> linarith [show 0 ≤ j.posPart.real A by positivity,
        show 0 ≤ j.negPart.real A by positivity]
    _ ≤ j.posPart.real Set.univ + j.negPart.real Set.univ := by
      exact add_le_add
        (measureReal_mono (Set.subset_univ A) (by finiteness))
        (measureReal_mono (Set.subset_univ A) (by finiteness))
    _ = SignedMeasure.totalVariationNorm Ω s := by
      rw [SignedMeasure.totalVariationNorm_apply]
      exact (SignedMeasure.totalVariation_real_univ_eq_jordan s).symm

end SignedMeasure
end MeasureTheory
