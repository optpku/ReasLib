/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.TotalVariation
public import ReasLib.Probability.Coupling
public import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total variation and maximal coupling

The total variation distance between two probability measures bounds from
below the off-diagonal mass of every coupling. On a Polish Borel space with
measurable diagonal, a Hahn decomposition gives a coupling that attains the
bound. It puts the common part of the two measures on the diagonal and uses
a scaled product of their residual measures for the remaining mass.

The total variation norm of the signed difference is twice this minimum
disagreement probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17 and 18.
-/

open MeasureTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E]
/-- For any measurable event, the excess mass of the first marginal over the second is
bounded by the mass a coupling assigns outside the diagonal. -/
private theorem couplingOffDiagonal_ge_hahnExcess
    (P Q : ProbabilityMeasure E) {A : Set E} (hA : MeasurableSet A)
    {π : ProbabilityMeasure (E × E)} (hπ : IsCoupling π P Q) :
    (P : Measure E).real A - (Q : Measure E).real A ≤
      ((π : Measure (E × E)) ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal := by
  let μ : Measure (E × E) := (π : Measure (E × E))
  let offDiag : Set (E × E) := (Set.univ : Set (E × E)) \ Set.diagonal E
  have hPA :
      (P : Measure E).real A = μ.real (Prod.fst ⁻¹' A) := by
    -- Proof comment: the first marginal of a coupling is `P`, so `P(A)` is the mass of the
    -- first-coordinate preimage of `A`.
    have hfst : μ (Prod.fst ⁻¹' A) = (P : Measure E) A := by
      have hfst' : μ.fst A = (P : Measure E) A := by
        simpa [μ] using congrArg (fun ν : Measure E ↦ ν A) hπ.1
      calc
        μ (Prod.fst ⁻¹' A) = μ.fst A := by rw [Measure.fst_apply hA]
        _ = (P : Measure E) A := hfst'
    rw [Measure.real_def, Measure.real_def]
    exact congrArg ENNReal.toReal hfst.symm
  have hQA :
      (Q : Measure E).real A = μ.real (Prod.snd ⁻¹' A) := by
    -- Proof comment: the second marginal identity gives the analogous formula for `Q(A)`.
    have hsnd : μ (Prod.snd ⁻¹' A) = (Q : Measure E) A := by
      have hsnd' : μ.snd A = (Q : Measure E) A := by
        simpa [μ] using congrArg (fun ν : Measure E ↦ ν A) hπ.2
      calc
        μ (Prod.snd ⁻¹' A) = μ.snd A := by rw [Measure.snd_apply hA]
        _ = (Q : Measure E) A := hsnd'
    rw [Measure.real_def, Measure.real_def]
    exact congrArg ENNReal.toReal hsnd.symm
  have hfst_preimage :
      Prod.fst ⁻¹' A = (A ×ˢ A) ∪ (A ×ˢ Aᶜ) := by
    ext z
    by_cases hz : z.2 ∈ A <;> simp [hz]
  have hsnd_preimage :
      Prod.snd ⁻¹' A = (A ×ˢ A) ∪ (Aᶜ ×ˢ A) := by
    ext z
    by_cases hz : z.1 ∈ A <;> simp [hz]
  have hAA_disjoint : Disjoint (A ×ˢ A : Set (E × E)) (A ×ˢ Aᶜ) := by
    rw [Set.disjoint_left]
    intro z hzAA hzAAc
    exact hzAAc.2 hzAA.2
  have hAA'_disjoint : Disjoint (A ×ˢ A : Set (E × E)) (Aᶜ ×ˢ A) := by
    rw [Set.disjoint_left]
    intro z hzAA hzAcA
    exact hzAcA.1 hzAA.1
  have hfst_split :
      μ.real (Prod.fst ⁻¹' A) = μ.real (A ×ˢ A) + μ.real (A ×ˢ Aᶜ) := by
    -- Proof comment: the first-coordinate preimage splits into the diagonal rectangle `A × A`
    -- and the off-diagonal rectangle `A × Aᶜ`.
    rw [hfst_preimage, measureReal_union hAA_disjoint (hA.prod hA.compl)]
  have hsnd_split :
      μ.real (Prod.snd ⁻¹' A) = μ.real (A ×ˢ A) + μ.real (Aᶜ ×ˢ A) := by
    -- Proof comment: the second-coordinate preimage has the symmetric split.
    rw [hsnd_preimage, measureReal_union hAA'_disjoint (hA.compl.prod hA)]
  have hAAc_subset : (A ×ˢ Aᶜ : Set (E × E)) ⊆ offDiag := by
    -- Proof comment: points in `A × Aᶜ` cannot lie on the diagonal because their coordinates lie
    -- on opposite sides of the partition.
    intro z hz
    refine ⟨by simp, ?_⟩
    intro hzDiag
    have hzEq : z.1 = z.2 := by simpa [Set.mem_diagonal] using hzDiag
    have hz2A : z.2 ∈ A := by simpa [hzEq] using hz.1
    exact hz.2 hz2A
  have hAAc_le :
      μ.real (A ×ˢ Aᶜ : Set (E × E)) ≤ μ.real offDiag :=
    measureReal_mono hAAc_subset
  have hAcA_nonneg : 0 ≤ μ.real (Aᶜ ×ˢ A : Set (E × E)) := by positivity
  calc
    (P : Measure E).real A - (Q : Measure E).real A
      = (μ.real (A ×ˢ A) + μ.real (A ×ˢ Aᶜ)) -
          (μ.real (A ×ˢ A) + μ.real (Aᶜ ×ˢ A)) := by
            rw [hPA, hQA, hfst_split, hsnd_split]
    _ = μ.real (A ×ˢ Aᶜ) - μ.real (Aᶜ ×ˢ A) := by ring
    _ ≤ μ.real (A ×ˢ Aᶜ) := by linarith
    _ ≤ μ.real offDiag := hAAc_le
    _ = ((π : Measure (E × E)) offDiag).toReal := by
          rw [Measure.real_def]

/-- The total variation distance between two probability measures is bounded by the mass
that any coupling of them assigns outside the diagonal. -/
public theorem totalVariationDistance_le_couplingOffDiagonal
    (P Q : ProbabilityMeasure E) {π : ProbabilityMeasure (E × E)} (hπ : IsCoupling π P Q) :
    totalVariationDistance P Q ≤
      ((π : Measure (E × E)) ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal := by
  obtain ⟨A, hA⟩ := exists_isHahnDecomposition (Q : Measure E) (P : Measure E)
  rw [totalVariationDistance_eq_hahnExcess P Q hA.measurableSet hA.le_on hA.ge_on_compl]
  exact couplingOffDiagonal_ge_hahnExcess P Q hA.measurableSet hπ

variable [TopologicalSpace E] [BorelSpace E] [PolishSpace E] [MeasurableEq E]

omit [TopologicalSpace E] [BorelSpace E] [PolishSpace E] [MeasurableEq E] in
/-- A Hahn decomposition set yields the common part and the two residual
measures whose masses equal `totalVariationDistance P Q`. -/
private theorem hahnResidualDecomposition
    (P Q : ProbabilityMeasure E) {A : Set E} (hA : MeasurableSet A)
    (hA_le : (Q : Measure E).restrict A ≤ (P : Measure E).restrict A)
    (hAc_le : (P : Measure E).restrict Aᶜ ≤ (Q : Measure E).restrict Aᶜ) :
    let α : Measure E := (Q : Measure E).restrict A + (P : Measure E).restrict Aᶜ
    let ρ : Measure E := (P : Measure E).restrict A - (Q : Measure E).restrict A
    let σ : Measure E := (Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ
    (P : Measure E) = α + ρ ∧
      (Q : Measure E) = α + σ ∧
      ρ Aᶜ = 0 ∧
      σ A = 0 ∧
      (P : Measure E).real A - (Q : Measure E).real A = totalVariationDistance P Q ∧
      ρ.real Set.univ = totalVariationDistance P Q ∧
      σ.real Set.univ = totalVariationDistance P Q := by
  dsimp only
  have hP_decomp :
      (P : Measure E) =
        ((Q : Measure E).restrict A + (P : Measure E).restrict Aᶜ) +
          ((P : Measure E).restrict A - (Q : Measure E).restrict A) := by
    -- Proof comment: split `P` across the Hahn partition and then replace the `A` piece by the
    -- common part plus the positive residual.
    calc
      (P : Measure E) = (P : Measure E).restrict A + (P : Measure E).restrict Aᶜ := by
        simpa using (Measure.restrict_add_restrict_compl (μ := (P : Measure E)) hA).symm
      _ = (((P : Measure E).restrict A - (Q : Measure E).restrict A) +
            (Q : Measure E).restrict A) + (P : Measure E).restrict Aᶜ := by
          rw [Measure.sub_add_cancel_of_le hA_le]
      _ = ((Q : Measure E).restrict A + (P : Measure E).restrict Aᶜ) +
            ((P : Measure E).restrict A - (Q : Measure E).restrict A) := by
          rw [add_assoc,
            add_left_comm ((P : Measure E).restrict A - (Q : Measure E).restrict A)
              ((Q : Measure E).restrict A) ((P : Measure E).restrict Aᶜ),
            add_comm ((P : Measure E).restrict A - (Q : Measure E).restrict A)
              ((P : Measure E).restrict Aᶜ),
            ← add_assoc]
  have hQ_decomp :
      (Q : Measure E) =
        ((Q : Measure E).restrict A + (P : Measure E).restrict Aᶜ) +
          ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ) := by
    -- Proof comment: the same partition argument for `Q` uses the residual on `Aᶜ`.
    calc
      (Q : Measure E) = (Q : Measure E).restrict A + (Q : Measure E).restrict Aᶜ := by
        simpa using (Measure.restrict_add_restrict_compl (μ := (Q : Measure E)) hA).symm
      _ = (Q : Measure E).restrict A +
            (((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ) +
              (P : Measure E).restrict Aᶜ) := by
          rw [Measure.sub_add_cancel_of_le hAc_le]
      _ = ((Q : Measure E).restrict A + (P : Measure E).restrict Aᶜ) +
            ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ) := by
          rw [add_assoc,
            add_comm ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ)
              ((P : Measure E).restrict Aᶜ),
            ← add_assoc]
  have hρ_compl :
      (((P : Measure E).restrict A - (Q : Measure E).restrict A) Aᶜ) = 0 := by
    -- Proof comment: both restricted pieces vanish on `Aᶜ`, so the positive residual is supported
    -- on `A`.
    rw [Measure.sub_apply hA.compl hA_le]
    simp [Measure.restrict_apply, hA.compl]
  have hσ_A :
      (((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ) A) = 0 := by
    -- Proof comment: symmetrically, the negative residual is supported on `Aᶜ`.
    rw [Measure.sub_apply hA hAc_le]
    simp [Measure.restrict_apply, hA]
  have hsub_compl_zero :
      (((P : Measure E) - (Q : Measure E)).restrict Aᶜ) = 0 := by
    -- Proof comment: on the Hahn negative side there is no positive part of `P - Q`.
    exact Measure.restrict_eq_zero.2
      (Measure.sub_apply_eq_zero_of_restrict_le_restrict hAc_le hA.compl)
  have hsub_A_zero :
      (((Q : Measure E) - (P : Measure E)).restrict A) = 0 := by
    -- Proof comment: reversing the pair gives the same vanishing statement on `A`.
    exact Measure.restrict_eq_zero.2
      (Measure.sub_apply_eq_zero_of_restrict_le_restrict hA_le hA)
  have hρ_eq :
      (P : Measure E).restrict A - (Q : Measure E).restrict A = (P : Measure E) - (Q : Measure E) := by
    -- Proof comment: the whole positive Jordan part of `P - Q` lives on `A`.
    calc
      (P : Measure E).restrict A - (Q : Measure E).restrict A
          = (((P : Measure E) - (Q : Measure E)).restrict A) := by
              rw [← Measure.restrict_sub_eq_restrict_sub_restrict hA]
      _ = (((P : Measure E) - (Q : Measure E)).restrict A) +
            (((P : Measure E) - (Q : Measure E)).restrict Aᶜ) := by
              rw [hsub_compl_zero, add_zero]
      _ = (P : Measure E) - (Q : Measure E) := by
              simpa using
                (Measure.restrict_add_restrict_compl (μ := (P : Measure E) - (Q : Measure E)) hA)
  have hσ_eq :
      (Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ = (Q : Measure E) - (P : Measure E) := by
    -- Proof comment: the reversed positive Jordan part is concentrated on the complement side.
    calc
      (Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ
          = (((Q : Measure E) - (P : Measure E)).restrict Aᶜ) := by
              rw [← Measure.restrict_sub_eq_restrict_sub_restrict hA.compl]
      _ = (((Q : Measure E) - (P : Measure E)).restrict A) +
            (((Q : Measure E) - (P : Measure E)).restrict Aᶜ) := by
              rw [hsub_A_zero, zero_add]
      _ = (Q : Measure E) - (P : Measure E) := by
              simpa using
                (Measure.restrict_add_restrict_compl (μ := (Q : Measure E) - (P : Measure E)) hA)
  have hρ_mass :
      ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ =
        (P : Measure E).real A - (Q : Measure E).real A := by
    -- Proof comment: the residual mass on `A` is exactly the Hahn excess on `A`.
    calc
      ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ
          = ((((P : Measure E).restrict A) Set.univ - ((Q : Measure E).restrict A) Set.univ).toReal) := by
              simp [Measure.real_def, Measure.sub_apply MeasurableSet.univ hA_le]
      _ = ((P : Measure E).restrict A).real Set.univ -
            ((Q : Measure E).restrict A).real Set.univ := by
              rw [ENNReal.toReal_sub_of_le (hA_le Set.univ) (measure_ne_top _ _),
                Measure.real_def, Measure.real_def]
      _ = (P : Measure E).real A - (Q : Measure E).real A := by
              rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  have hσ_mass :
      ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ =
        (Q : Measure E).real Aᶜ - (P : Measure E).real Aᶜ := by
    -- Proof comment: the complement residual mass is the complementary excess.
    calc
      ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ
          = ((((Q : Measure E).restrict Aᶜ) Set.univ - ((P : Measure E).restrict Aᶜ) Set.univ).toReal) := by
              simp [Measure.real_def, Measure.sub_apply MeasurableSet.univ hAc_le]
      _ = ((Q : Measure E).restrict Aᶜ).real Set.univ -
            ((P : Measure E).restrict Aᶜ).real Set.univ := by
              rw [ENNReal.toReal_sub_of_le (hAc_le Set.univ) (measure_ne_top _ _),
                Measure.real_def, Measure.real_def]
      _ = (Q : Measure E).real Aᶜ - (P : Measure E).real Aᶜ := by
              rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ]
  have hmass_eq :
      ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ =
        ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ := by
    -- Proof comment: because `P` and `Q` both have total mass `1`, the excess on `A` equals the
    -- deficit on `Aᶜ`.
    rw [hρ_mass, hσ_mass, measureReal_compl (μ := (P : Measure E)) hA,
      measureReal_compl (μ := (Q : Measure E)) hA]
    simp [probReal_univ]
  have htvNorm :
      SignedMeasure.totalVariationNorm E
          ((P : Measure E).toSignedMeasure - (Q : Measure E).toSignedMeasure) =
        ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ +
          ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ := by
    -- Proof comment: after identifying the residuals with the global Jordan parts, the total
    -- variation norm is the sum of their masses.
    calc
      SignedMeasure.totalVariationNorm E
          ((P : Measure E).toSignedMeasure - (Q : Measure E).toSignedMeasure)
          = (((P : Measure E) - (Q : Measure E)).real Set.univ) +
              (((Q : Measure E) - (P : Measure E)).real Set.univ) := by
                simpa only [SignedMeasure.totalVariationNorm_apply,
                  Measure.toJordanDecomposition_toSignedMeasure_sub,
                  Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
                  Measure.jordanDecompositionOfToSignedMeasureSub_negPart] using
                  (SignedMeasure.totalVariation_real_univ_eq_jordan
                    ((P : Measure E).toSignedMeasure - (Q : Measure E).toSignedMeasure))
      _ = ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ +
            ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ := by
              rw [← hρ_eq, ← hσ_eq]
  have hρ_tv :
      ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ =
        totalVariationDistance P Q := by
    -- Proof comment: equal positive and negative residual masses turn the half-norm formula into
    -- the claimed identity for `ρ`.
    calc
      ((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ
          = ((((P : Measure E).restrict A - (Q : Measure E).restrict A).real Set.univ) +
              (((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ)) / 2 := by
                rw [hmass_eq]
                ring
      _ = SignedMeasure.totalVariationNorm E
            ((P : Measure E).toSignedMeasure - (Q : Measure E).toSignedMeasure) / 2 := by
                rw [htvNorm]
      _ = totalVariationDistance P Q := by
                rw [totalVariationDistance_eq_half_totalVariationNorm]
  have hσ_tv :
      ((Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ).real Set.univ =
        totalVariationDistance P Q := by
    -- Proof comment: the complement residual has the same mass as `ρ`, so it realizes the same
    -- total variation distance.
    rw [← hρ_tv, hmass_eq]
  have hExcess_tv :
      (P : Measure E).real A - (Q : Measure E).real A = totalVariationDistance P Q := by
    -- Proof comment: the Hahn excess is exactly the mass of `ρ`, and that mass is already
    -- identified with `totalVariationDistance`.
    rw [← hρ_mass, hρ_tv]
  exact ⟨hP_decomp, hQ_decomp, hρ_compl, hσ_A, hExcess_tv, hρ_tv, hσ_tv⟩

omit [TopologicalSpace E] [BorelSpace E] [PolishSpace E] [MeasurableEq E] in
/-- The diagonal pushforward of a measure has the original first
marginal. -/
private theorem map_diagonal_fst_eq (μ : Measure E) :
    Measure.map Prod.fst (Measure.map (fun x : E ↦ (x, x)) μ) = μ := by
  -- Proof comment: projecting after the diagonal embedding is the identity map.
  ext s hs
  calc
    Measure.map Prod.fst (Measure.map (fun x : E ↦ (x, x)) μ) s
        = (Measure.map (fun x : E ↦ (x, x)) μ) (Prod.fst ⁻¹' s) := by
            rw [Measure.map_apply measurable_fst hs]
    _ = μ ((fun x : E ↦ (x, x)) ⁻¹' (Prod.fst ⁻¹' s)) := by
            rw [Measure.map_apply (μ := μ) (f := fun x : E ↦ (x, x))
              (s := Prod.fst ⁻¹' s) (measurable_id.prodMk measurable_id) (measurable_fst hs)]
    _ = μ s := by rfl

omit [TopologicalSpace E] [BorelSpace E] [PolishSpace E] [MeasurableEq E] in
/-- The diagonal pushforward of a measure has the original second
marginal. -/
private theorem map_diagonal_snd_eq (μ : Measure E) :
    Measure.map Prod.snd (Measure.map (fun x : E ↦ (x, x)) μ) = μ := by
  -- Proof comment: the second projection also collapses the diagonal embedding back to the
  -- identity.
  ext s hs
  calc
    Measure.map Prod.snd (Measure.map (fun x : E ↦ (x, x)) μ) s
        = (Measure.map (fun x : E ↦ (x, x)) μ) (Prod.snd ⁻¹' s) := by
            rw [Measure.map_apply measurable_snd hs]
    _ = μ ((fun x : E ↦ (x, x)) ⁻¹' (Prod.snd ⁻¹' s)) := by
            rw [Measure.map_apply (μ := μ) (f := fun x : E ↦ (x, x))
              (s := Prod.snd ⁻¹' s) (measurable_id.prodMk measurable_id) (measurable_snd hs)]
    _ = μ s := by rfl

omit [TopologicalSpace E] [BorelSpace E] [PolishSpace E] in
/-- The diagonal pushforward gives zero mass to the off-diagonal set. -/
private theorem map_diagonal_offDiagonal_eq_zero (μ : Measure E) :
    Measure.map (fun x : E ↦ (x, x)) μ
      ((Set.univ : Set (E × E)) \ Set.diagonal E) = 0 := by
  -- Proof comment: a diagonal point never lands in the complement of the diagonal.
  have hOff :
      MeasurableSet (((Set.univ : Set (E × E)) \ Set.diagonal E)) := by
    convert (measurableSet_diagonal : MeasurableSet (Set.diagonal E)).compl using 1
    ext z
    simp
  rw [Measure.map_apply (μ := μ) (f := fun x : E ↦ (x, x)) (s := ((Set.univ : Set (E × E)) \ Set.diagonal E))
      (measurable_id.prodMk measurable_id) hOff]
  simp [Set.diagonal]

omit [BorelSpace E] [MeasurableEq E] in
/-- Dividing the product of two finite residual measures of equal mass by that mass gives
the first residual measure as its first marginal. -/
private theorem scaledResidualProduct_fst_eq
    (ρ σ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hMass : σ Set.univ = ρ Set.univ) :
    Measure.map Prod.fst ((ρ Set.univ)⁻¹ • (ρ.prod σ)) = ρ := by
  by_cases hρ0 : ρ Set.univ = 0
  · -- Proof comment: if the residual mass vanishes, then both residual measures are zero and the
    -- scaled product vanishes as well.
    have hρ_zero : ρ = 0 := Measure.measure_univ_eq_zero.mp hρ0
    have hσ0 : σ Set.univ = 0 := by rw [hMass, hρ0]
    have hσ_zero : σ = 0 := Measure.measure_univ_eq_zero.mp hσ0
    simp [hρ_zero, hσ_zero]
  · -- Proof comment: away from the zero-mass case, one scalar cancellation turns the first
    -- marginal of the normalized product into `ρ`.
    calc
      Measure.map Prod.fst ((ρ Set.univ)⁻¹ • (ρ.prod σ))
          = (ρ Set.univ)⁻¹ • Measure.map Prod.fst (ρ.prod σ) := by
              exact Measure.map_smul _ measurable_fst.aemeasurable
      _ = (ρ Set.univ)⁻¹ • ((σ Set.univ) • ρ) := by
              rw [Measure.map_fst_prod]
      _ = ((ρ Set.univ)⁻¹ * σ Set.univ) • ρ := by
              rw [smul_smul]
      _ = ((ρ Set.univ)⁻¹ * ρ Set.univ) • ρ := by
              rw [hMass]
      _ = ρ := by
              rw [ENNReal.inv_mul_cancel hρ0 (measure_ne_top _ _), one_smul]

omit [BorelSpace E] [MeasurableEq E] in
/-- Dividing the product of two finite residual measures of equal mass by that mass gives
the second residual measure as its second marginal. -/
private theorem scaledResidualProduct_snd_eq
    (ρ σ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hMass : ρ Set.univ = σ Set.univ) :
    Measure.map Prod.snd ((ρ Set.univ)⁻¹ • (ρ.prod σ)) = σ := by
  by_cases hρ0 : ρ Set.univ = 0
  · -- Proof comment: when the common residual mass is zero, both residual measures vanish.
    have hρ_zero : ρ = 0 := Measure.measure_univ_eq_zero.mp hρ0
    have hσ0 : σ Set.univ = 0 := by rw [← hMass, hρ0]
    have hσ_zero : σ = 0 := Measure.measure_univ_eq_zero.mp hσ0
    simp [hρ_zero, hσ_zero]
  · -- Proof comment: in the nonzero branch, the second marginal is another one-line scalar
    -- cancellation.
    calc
      Measure.map Prod.snd ((ρ Set.univ)⁻¹ • (ρ.prod σ))
          = (ρ Set.univ)⁻¹ • Measure.map Prod.snd (ρ.prod σ) := by
              exact Measure.map_smul _ measurable_snd.aemeasurable
      _ = (ρ Set.univ)⁻¹ • ((ρ Set.univ) • σ) := by
              rw [Measure.map_snd_prod]
      _ = ((ρ Set.univ)⁻¹ * ρ Set.univ) • σ := by
              rw [smul_smul]
      _ = σ := by
              rw [ENNReal.inv_mul_cancel hρ0 (measure_ne_top _ _), one_smul]

omit [BorelSpace E] [MeasurableEq E] in
/-- The normalized residual product lives off the diagonal because the
two residual measures live on opposite Hahn pieces. -/
private theorem scaledResidualProduct_diagonal_eq_zero
    {A : Set E} (ρ σ : Measure E) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (hρAc : ρ Aᶜ = 0) (hσA : σ A = 0) :
    ((ρ Set.univ)⁻¹ • (ρ.prod σ)) (Set.diagonal E) = 0 := by
  have hDiagSubset :
      Set.diagonal E ⊆ ((A ×ˢ A : Set (E × E)) ∪ (Aᶜ ×ˢ Aᶜ)) := by
    intro z hz
    have hzEq : z.1 = z.2 := by simpa [Set.mem_diagonal] using hz
    by_cases hzA : z.1 ∈ A
    · left
      exact ⟨hzA, by simpa [hzEq] using hzA⟩
    · right
      exact ⟨by simpa [Set.mem_compl] using hzA, by simpa [Set.mem_compl, hzEq] using hzA⟩
  have hAA_zero : (ρ.prod σ) (A ×ˢ A : Set (E × E)) = 0 := by
    rw [Measure.prod_prod]
    simp [hσA]
  have hAcAc_zero : (ρ.prod σ) (Aᶜ ×ˢ Aᶜ : Set (E × E)) = 0 := by
    rw [Measure.prod_prod]
    simp [hρAc]
  have hUnion_zero :
      (ρ.prod σ) (((A ×ˢ A : Set (E × E)) ∪ (Aᶜ ×ˢ Aᶜ))) = 0 := by
    exact measure_union_null hAA_zero hAcAc_zero
  have hProdDiag_zero : (ρ.prod σ) (Set.diagonal E) = 0 :=
    measure_mono_null hDiagSubset hUnion_zero
  -- Proof comment: scaling preserves the zero diagonal mass of the raw residual product.
  rw [Measure.smul_apply, smul_eq_mul, hProdDiag_zero, mul_zero]

/-- On a Polish Borel space with measurable diagonal, a maximal coupling attains the total
variation distance as its off-diagonal mass. The coupling combines the common part on the
diagonal with the normalized product of the two residual measures. -/
public theorem existsCoupling_offDiagonal_eq_totalVariationDistance
    (P Q : ProbabilityMeasure E) :
    ∃ π : ProbabilityMeasure (E × E), IsCoupling π P Q ∧
      ((π : Measure (E × E))
        ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal =
        totalVariationDistance P Q := by
  rcases exists_isHahnDecomposition (Q : Measure E) (P : Measure E) with ⟨A, hA⟩
  let α : Measure E := (Q : Measure E).restrict A + (P : Measure E).restrict Aᶜ
  let ρ : Measure E := (P : Measure E).restrict A - (Q : Measure E).restrict A
  let σ : Measure E := (Q : Measure E).restrict Aᶜ - (P : Measure E).restrict Aᶜ
  rcases hahnResidualDecomposition P Q hA.measurableSet hA.le_on hA.ge_on_compl with
    ⟨hP_decomp, hQ_decomp, hρ_compl, hσ_A, -, hρ_tv, hσ_tv⟩
  let common : Measure (E × E) := Measure.map (fun x : E ↦ (x, x)) α
  let residual : Measure (E × E) := (ρ Set.univ)⁻¹ • (ρ.prod σ)
  let μ : Measure (E × E) := common + residual
  have hOffMeas :
      MeasurableSet (((Set.univ : Set (E × E)) \ Set.diagonal E)) := by
    convert (measurableSet_diagonal : MeasurableSet (Set.diagonal E)).compl using 1
    ext z
    simp
  have hMassEq : ρ Set.univ = σ Set.univ := by
    -- Proof comment: the two residual masses agree because the decomposition identifies both of
    -- their real masses with the same total variation distance.
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    simpa [Measure.real_def] using hρ_tv.trans hσ_tv.symm
  have hCommon_fst : Measure.map Prod.fst common = α := by
    -- Proof comment: the common part sits on the diagonal, so either projection recovers `α`.
    simpa [common] using map_diagonal_fst_eq (μ := α)
  have hCommon_snd : Measure.map Prod.snd common = α := by
    -- Proof comment: the second projection behaves identically on the diagonal common part.
    simpa [common] using map_diagonal_snd_eq (μ := α)
  have hResidual_fst : Measure.map Prod.fst residual = ρ := by
    -- Proof comment: the normalized residual product was calibrated so its first marginal is
    -- exactly the positive residual `ρ`.
    simpa [residual] using scaledResidualProduct_fst_eq ρ σ hMassEq.symm
  have hResidual_snd : Measure.map Prod.snd residual = σ := by
    -- Proof comment: the same normalization gives the second marginal `σ`.
    simpa [residual] using scaledResidualProduct_snd_eq ρ σ hMassEq
  have hμ_fst : Measure.map Prod.fst μ = (P : Measure E) := by
    -- Proof comment: adding the diagonal common part and the residual product reconstructs the
    -- first marginal decomposition `P = α + ρ`.
    calc
      Measure.map Prod.fst μ = Measure.map Prod.fst (common + residual) := by
        rfl
      _ = Measure.map Prod.fst common + Measure.map Prod.fst residual := by
        rw [Measure.map_add _ _ measurable_fst]
      _ = α + ρ := by rw [hCommon_fst, hResidual_fst]
      _ = (P : Measure E) := hP_decomp.symm
  have hμ_snd : Measure.map Prod.snd μ = (Q : Measure E) := by
    -- Proof comment: the second marginal similarly reconstructs `Q = α + σ`.
    calc
      Measure.map Prod.snd μ = Measure.map Prod.snd (common + residual) := by
        rfl
      _ = Measure.map Prod.snd common + Measure.map Prod.snd residual := by
        rw [Measure.map_add _ _ measurable_snd]
      _ = α + σ := by rw [hCommon_snd, hResidual_snd]
      _ = (Q : Measure E) := hQ_decomp.symm
  have hμ_prob : IsProbabilityMeasure μ := by
    -- Proof comment: once one marginal is `P`, the total mass of `μ` must be `1`.
    refine ⟨?_⟩
    calc
      μ Set.univ = Measure.map Prod.fst μ Set.univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ]
        simp
      _ = (P : Measure E) Set.univ := by rw [hμ_fst]
      _ = 1 := by simp
  let π : ProbabilityMeasure (E × E) := ⟨μ, hμ_prob⟩
  have hπ : IsCoupling π P Q := by
    -- Proof comment: the two marginal identities are exactly the coupling conditions.
    exact ⟨hμ_fst, hμ_snd⟩
  have hCommon_offDiag :
      common (((Set.univ : Set (E × E)) \ Set.diagonal E)) = 0 := by
    -- Proof comment: the diagonal common part never leaves the diagonal.
    simpa [common] using map_diagonal_offDiagonal_eq_zero (μ := α)
  have hResidual_diag :
      residual (Set.diagonal E) = 0 := by
    -- Proof comment: the residual product is supported on `A × Aᶜ`, so it has zero diagonal mass.
    simpa [residual] using scaledResidualProduct_diagonal_eq_zero (ρ := ρ) (σ := σ) hρ_compl hσ_A
  have hResidual_univ : residual Set.univ = ρ Set.univ := by
    -- Proof comment: the first marginal computation on `univ` identifies the total residual mass.
    calc
      residual Set.univ = Measure.map Prod.fst residual Set.univ := by
        rw [Measure.map_apply measurable_fst MeasurableSet.univ]
        simp
      _ = ρ Set.univ := by rw [hResidual_fst]
  have hResidual_offDiag :
      residual (((Set.univ : Set (E × E)) \ Set.diagonal E)) = residual Set.univ := by
    -- Proof comment: since the residual product gives zero mass to the diagonal, its off-diagonal
    -- mass is its full mass.
    have hOffEq :
        ((Set.univ : Set (E × E)) \ Set.diagonal E) = (Set.diagonal E)ᶜ := by
      ext z
      simp
    have hDiag_ne_top : residual (Set.diagonal E) ≠ ∞ := by simp [hResidual_diag]
    rw [hOffEq, measure_compl (measurableSet_diagonal : MeasurableSet (Set.diagonal E))
      hDiag_ne_top, hResidual_diag, tsub_zero]
  have hμ_offDiag :
      μ (((Set.univ : Set (E × E)) \ Set.diagonal E)) =
        residual (((Set.univ : Set (E × E)) \ Set.diagonal E)) := by
    -- Proof comment: the only off-diagonal mass comes from the residual product term.
    calc
      μ (((Set.univ : Set (E × E)) \ Set.diagonal E))
          = (common + residual) (((Set.univ : Set (E × E)) \ Set.diagonal E)) := by
              rfl
      _ = common (((Set.univ : Set (E × E)) \ Set.diagonal E)) +
            residual (((Set.univ : Set (E × E)) \ Set.diagonal E)) := by
              simp
      _ = residual (((Set.univ : Set (E × E)) \ Set.diagonal E)) := by
              rw [hCommon_offDiag, zero_add]
  refine ⟨π, hπ, ?_⟩
  -- Proof comment: the off-diagonal mass of the constructed coupling is exactly the residual mass,
  -- which the Hahn residual decomposition already identified with `totalVariationDistance`.
  calc
    ((π : Measure (E × E)) (((Set.univ : Set (E × E)) \ Set.diagonal E))).toReal
        = (μ (((Set.univ : Set (E × E)) \ Set.diagonal E))).toReal := by
            rfl
    _ = (residual (((Set.univ : Set (E × E)) \ Set.diagonal E))).toReal := by
            rw [hμ_offDiag]
    _ = (residual Set.univ).toReal := by
            rw [hResidual_offDiag]
    _ = (ρ Set.univ).toReal := by
            rw [hResidual_univ]
    _ = ρ.real Set.univ := by
            rw [Measure.real_def]
    _ = totalVariationDistance P Q := hρ_tv

/-- On a Polish Borel space with measurable diagonal, the total variation distance is the infimum
of the probability that the two coordinates disagree, over couplings of the measures. -/
public theorem totalVariationDistance_eq_sInf_couplings_offDiagonal
    (P Q : ProbabilityMeasure E) :
    totalVariationDistance P Q =
      sInf {r : ℝ | ∃ π : ProbabilityMeasure (E × E),
        IsCoupling π P Q ∧
          r = ((π : Measure (E × E))
            ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal} := by
  let S : Set ℝ := {r : ℝ | ∃ π : ProbabilityMeasure (E × E),
    IsCoupling π P Q ∧
      r = ((π : Measure (E × E))
        ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal}
  rcases exists_isHahnDecomposition (Q : Measure E) (P : Measure E) with ⟨A, hA⟩
  rcases hahnResidualDecomposition P Q hA.measurableSet hA.le_on hA.ge_on_compl with
    ⟨_, _, _, _, hExcess_tv, _, _⟩
  have hS_nonempty : S.Nonempty := by
    rcases existsCoupling_offDiagonal_eq_totalVariationDistance P Q with ⟨π, hπ, hπ_offDiag⟩
    exact ⟨totalVariationDistance P Q, by simpa [S] using ⟨π, hπ, hπ_offDiag.symm⟩⟩
  have hS_bddBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    intro r hr
    rcases hr with ⟨π, hπ, rfl⟩
    exact ENNReal.toReal_nonneg
  change totalVariationDistance P Q = sInf S
  refine le_antisymm ?_ ?_
  · -- Proof comment: every coupling must spend at least the Hahn excess outside the diagonal, so
    -- `totalVariationDistance` is a lower bound for the whole coupling cost set.
    show totalVariationDistance P Q ≤ sInf S
    refine le_csInf hS_nonempty ?_
    intro r hr
    rcases hr with ⟨π, hπ, rfl⟩
    calc
      totalVariationDistance P Q = (P : Measure E).real A - (Q : Measure E).real A := by
        exact hExcess_tv.symm
      _ ≤ ((π : Measure (E × E)) ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal :=
        couplingOffDiagonal_ge_hahnExcess P Q hA.measurableSet hπ
  · -- Proof comment: the maximal coupling built above is one admissible point of the infimum set
    -- and attains `totalVariationDistance`.
    show sInf S ≤ totalVariationDistance P Q
    rcases existsCoupling_offDiagonal_eq_totalVariationDistance P Q with ⟨π, hπ, hπ_offDiag⟩
    exact csInf_le hS_bddBelow (by simpa [S] using ⟨π, hπ, hπ_offDiag.symm⟩)

/-- On a Polish Borel space with measurable diagonal, the total variation norm of the signed
difference of two probability measures equals twice the infimum of the probability that the
two coordinates disagree, over couplings of the measures. -/
public theorem totalVariationNorm_eq_two_mul_sInf_couplings_offDiagonal
    (P Q : ProbabilityMeasure E) :
    SignedMeasure.totalVariationNorm E
        ((P : Measure E).toSignedMeasure - (Q : Measure E).toSignedMeasure) =
      2 * sInf {r : ℝ | ∃ π : ProbabilityMeasure (E × E),
        IsCoupling π P Q ∧
          r = ((π : Measure (E × E))
            ((Set.univ : Set (E × E)) \ Set.diagonal E)).toReal} := by
  rw [totalVariationNorm_eq_two_mul_totalVariationDistance,
    totalVariationDistance_eq_sInf_couplings_offDiagonal]

end ProbabilityTheory
