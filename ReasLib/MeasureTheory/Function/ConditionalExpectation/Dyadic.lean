/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Lebesgue.Dyadic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Integral.Average
import ReasLib.MeasureTheory.Function.ConditionalExpectation.Partition
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic conditional expectations on the unit interval

The dyadic filtration is generated at each level by the half-open dyadic cells
of `[0,1)`. For Lebesgue measure restricted to `[0,1]`, the conditional
expectation of an integrable real function at that level agrees almost
everywhere with the function of cell averages. Lebesgue differentiation gives
almost-everywhere convergence of these averages to the original function.
-/

public section

open Filter
open scoped BigOperators MeasureTheory Topology

namespace MeasureTheory

noncomputable section

private def dyadicCompletionResidualSet (n : ℕ) : Set ℝ :=
  (⋃ k : Fin (2 ^ n), dyadicInterval n k)ᶜ

private def dyadicCompletionAtom (n : ℕ) : Option (Fin (2 ^ n)) → Set ℝ
  | some k => dyadicInterval n k
  | none => dyadicCompletionResidualSet n

private theorem measurableSet_dyadicCompletionResidualSet (n : ℕ) :
    MeasurableSet (dyadicCompletionResidualSet n) := by
  rw [dyadicCompletionResidualSet]
  exact (MeasurableSet.iUnion fun k ↦ measurableSet_dyadicInterval n k).compl

private theorem measurableSet_dyadicCompletionAtom (n : ℕ) (i : Option (Fin (2 ^ n))) :
    MeasurableSet (dyadicCompletionAtom n i) := by
  cases i with
  | none =>
      simpa [dyadicCompletionAtom] using measurableSet_dyadicCompletionResidualSet n
  | some k =>
      simpa [dyadicCompletionAtom] using measurableSet_dyadicInterval n k

private theorem measurableSet_dyadicCompletionResidualSet_generateFrom (n : ℕ) :
    MeasurableSet[MeasurableSpace.generateFrom (Set.range (dyadicInterval n))]
      (dyadicCompletionResidualSet n) := by
  rw [dyadicCompletionResidualSet]
  refine (MeasurableSet.iUnion fun k ↦ ?_).compl
  exact MeasurableSpace.measurableSet_generateFrom
    (show dyadicInterval n k ∈ Set.range (dyadicInterval n) from ⟨k, rfl⟩)

private theorem generateFrom_dyadicCompletionAtom_eq (n : ℕ) :
    MeasurableSpace.generateFrom (Set.range (dyadicCompletionAtom n)) =
      MeasurableSpace.generateFrom (Set.range (dyadicInterval n)) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨i, rfl⟩
    cases i with
    | none =>
        exact measurableSet_dyadicCompletionResidualSet_generateFrom n
    | some k =>
        exact MeasurableSpace.measurableSet_generateFrom
          (show dyadicInterval n k ∈ Set.range (dyadicInterval n) from ⟨k, rfl⟩)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨k, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      (show dyadicCompletionAtom n (Option.some k) ∈ Set.range (dyadicCompletionAtom n) from
        ⟨Option.some k, rfl⟩)

/-- The dyadic cells and the complement of their union are pairwise disjoint. -/
private theorem pairwiseDisjoint_dyadicCompletionAtom (n : ℕ) :
    Pairwise fun i j : Option (Fin (2 ^ n)) ↦ Disjoint (dyadicCompletionAtom n i) (dyadicCompletionAtom n j) := by
  -- The residual atom is the complement of the dyadic union, so it is disjoint from every cell.
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => cases hij rfl
      | some k =>
          refine Set.disjoint_left.2 ?_
          intro x hx₁ hx₂
          exact hx₁ (Set.mem_iUnion.2 ⟨k, hx₂⟩)
  | some k =>
      cases j with
      | none =>
          refine Set.disjoint_left.2 ?_
          intro x hx₁ hx₂
          exact hx₂ (Set.mem_iUnion.2 ⟨k, hx₁⟩)
      | some l =>
          have hkl : k ≠ l := by
            intro h
            apply hij
            simp [h]
          simpa [dyadicCompletionAtom] using dyadicInterval_disjoint hkl

/-- The set average on a level-`n` dyadic cell is `2^n` times its restricted-Lebesgue integral. -/
private theorem dyadicInterval_setAverage_eq_scaledIntegral (f : ℝ → ℝ) (n : ℕ)
    (k : Fin (2 ^ n)) :
    ⨍ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ((2 : ℝ) ^ n) * ∫ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  -- The cell has measure `2^{-n}`, so inverting the measure multiplies by `2^n`.
  rw [setAverage_eq, dyadicInterval_measureReal n k]
  simp [smul_eq_mul]

private theorem dyadicFiltration_mono :
    Monotone fun n : ℕ ↦ MeasurableSpace.generateFrom (Set.range (dyadicInterval n)) := by
  apply monotone_nat_of_le_succ
  intro n
  refine MeasurableSpace.generateFrom_le ?_
  rintro s ⟨k, rfl⟩
  let k₀ : Fin (2 ^ (n + 1)) := ⟨2 * (k : ℕ), by
    rw [pow_succ, Nat.mul_comm]
    omega⟩
  let k₁ : Fin (2 ^ (n + 1)) := ⟨2 * (k : ℕ) + 1, by
    rw [pow_succ, Nat.mul_comm]
    omega⟩
  have hsplit : dyadicInterval n k = dyadicInterval (n + 1) k₀ ∪ dyadicInterval (n + 1) k₁ :=
    dyadicInterval_split_succ n k
  rw [hsplit]
  have measurableCell (i : Fin (2 ^ (n + 1))) :
      MeasurableSet[MeasurableSpace.generateFrom (Set.range (dyadicInterval (n + 1)))]
        (dyadicInterval (n + 1) i) :=
    MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩
  exact (measurableCell k₀).union (measurableCell k₁)

/-- The canonical filtration whose `n`-th stage is generated by the level-`n` dyadic intervals on
`[0,1)`. -/
@[expose] def dyadicFiltration : Filtration ℕ (borel ℝ) where
  seq n := MeasurableSpace.generateFrom (Set.range (dyadicInterval n))
  mono' := by exact dyadicFiltration_mono
  le' n := MeasurableSpace.generateFrom_le fun s hs ↦ by
    rcases hs with ⟨k, rfl⟩
    exact measurableSet_dyadicInterval n k

/-- At level `n` the dyadic filtration consists of the measurable space generated by the
level-`n` half-open cells. -/
theorem dyadicFiltration_apply (n : ℕ) :
    dyadicFiltration n = MeasurableSpace.generateFrom (Set.range (dyadicInterval n)) := rfl

/-- The `n`-th dyadic averaging approximation of a function on `[0,1]`, extended by `0` off the
level-`n` dyadic cells. -/
@[expose] def dyadicAverage (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  fun x ↦
    ∑ k : Fin (2 ^ n),
      Set.indicator
        (dyadicInterval n k)
        (fun _ ↦
          ((2 : ℝ) ^ n) *
            (∫ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1))))
        x

/-- The dyadic averaging approximation is the finite indicator sum of the set averages of
`f` on the dyadic cells for Lebesgue measure restricted to `[0,1]`. -/
theorem dyadicAverage_eq_sum_setAverage (f : ℝ → ℝ) (n : ℕ) :
    dyadicAverage f n =
      fun x ↦
        ∑ k : Fin (2 ^ n),
          Set.indicator (dyadicInterval n k)
            (fun _ ↦ ⨍ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) x := by
  -- Rewrite every coefficient in the finite sum using the set-average formula.
  funext x
  simp [dyadicAverage, dyadicInterval_setAverage_eq_scaledIntegral]

/-- For an integrable real function on the unit interval, dyadic averaging agrees almost
everywhere with conditional expectation onto the σ-algebra generated by the level-`n` cells. -/
theorem dyadicAverage_ae_eq_condExp {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Icc (0 : ℝ) 1))) (n : ℕ) :
    dyadicAverage f n =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (volume.restrict (Set.Icc (0 : ℝ) 1))[f | dyadicFiltration n] := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hcover : ⋃ i, dyadicCompletionAtom n i = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ k : Fin (2 ^ n), dyadicInterval n k
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨some k, hk⟩
    · exact Set.mem_iUnion.mpr ⟨none, hx⟩
  have hcond := @condExp_generateFrom_ae_eq_countable_partition_formula ℝ _ _ _ μ hprob
    (dyadicCompletionAtom n) (measurableSet_dyadicCompletionAtom n)
    (pairwiseDisjoint_dyadicCompletionAtom n) hcover f hf
  rw [generateFrom_dyadicCompletionAtom_eq n, ← dyadicFiltration_apply n] at hcond
  rw [dyadicAverage_eq_sum_setAverage]
  change _ =ᵐ[μ] μ[f | dyadicFiltration n]
  refine (hcond.trans ?_).symm
  have hmem : ∀ᵐ x ∂μ, x ∈ Set.Ico (0 : ℝ) 1 := by
    change ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), x ∈ Set.Ico (0 : ℝ) 1
    rw [← restrict_Ico_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [hmem] with x hx
  have hnot_mem : x ∉ dyadicCompletionResidualSet n := by
    simpa [dyadicCompletionResidualSet, iUnion_dyadicInterval_eq_Ico n] using hx
  rw [tsum_fintype, Fintype.sum_option]
  simp [dyadicCompletionAtom, hnot_mem, μ]

/-- At a point in a dyadic cell, the dyadic averaging approximation equals the set average on that cell. -/
theorem dyadicAverage_apply_of_mem {f : ℝ → ℝ} {n : ℕ}
    {k : Fin (2 ^ n)} {x : ℝ} (hx : x ∈ dyadicInterval n k) :
    dyadicAverage f n x = ⨍ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  -- Rewrite by the partition formula and keep only the unique dyadic atom containing `x`.
  rw [dyadicAverage_eq_sum_setAverage]
  change
      (∑ j : Fin (2 ^ n),
        Set.indicator (dyadicInterval n j)
          (fun _ ↦ ⨍ y in dyadicInterval n j, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) x) =
        ⨍ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1))
  classical
  rw [Finset.sum_eq_single k]
  · simp [hx]
  · intro j _ hjk
    have hxj : x ∉ dyadicInterval n j := by
      intro hx'
      exact (Set.disjoint_left.mp <| dyadicInterval_disjoint (n := n) (k := j) (l := k) hjk) hx' hx
    simp [hxj]
  · simp

/-- The restricted-Lebesgue average over a half-open dyadic cell equals the ambient-Lebesgue
average of the truncated function over the closed cell. -/
private theorem dyadicInterval_setAverage_eq_closedCellAverage_indicator (f : ℝ → ℝ) (n : ℕ)
    (k : Fin (2 ^ n)) :
    let g := Set.indicator (Set.Icc (0 : ℝ) 1) f
    ⨍ y in dyadicInterval n k, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ⨍ y in Set.Icc ((k : ℝ) / (2 : ℝ) ^ n) ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
        g y ∂volume := by
  -- First replace the restricted measure by `volume`, then close the right endpoint a.e.
  dsimp
  let s := dyadicInterval n k
  have hsubset : s ⊆ Set.Icc (0 : ℝ) 1 := dyadicInterval_subset_unitInterval n k
  have hrestrict : Measure.restrict (volume.restrict (Set.Icc (0 : ℝ) 1)) s = volume.restrict s := by
    exact Measure.restrict_restrict_of_subset hsubset
  have hmeasure : (volume.restrict (Set.Icc (0 : ℝ) 1)) s = volume s := by
    simpa [Measure.restrict_apply_univ] using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hrestrict
  calc
    ⨍ y in s, f y ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = ⨍ y in s, f y ∂volume := by
      rw [setAverage_eq', setAverage_eq', hmeasure, hrestrict]
    _ = ⨍ y in s, (Set.indicator (Set.Icc (0 : ℝ) 1) f) y ∂volume := by
      apply (setAverage_congr_fun (measurableSet_dyadicInterval n k) ?_).symm
      exact Eventually.of_forall fun y hy ↦ by
        simp [hsubset hy]
    _ =
        ⨍ y in Set.Icc ((k : ℝ) / (2 : ℝ) ^ n) ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
          (Set.indicator (Set.Icc (0 : ℝ) 1) f) y ∂volume := by
      apply setAverage_congr
      simpa [s, dyadicInterval] using
        (Ico_ae_eq_Icc (μ := volume) (a := (k : ℝ) / (2 : ℝ) ^ n)
          (b := (((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))

/-- A closed dyadic cell is the closed ball of dyadic radius centered at its midpoint. -/
private theorem dyadicClosedCell_eq_closedBall (n : ℕ) (k : Fin (2 ^ n)) :
    Set.Icc ((k : ℝ) / (2 : ℝ) ^ n) ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
      Metric.closedBall ((((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)))
        (((2 : ℝ) ^ (n + 1))⁻¹) := by
  -- Normalize the midpoint and radius in `Real.Icc_eq_closedBall`.
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcenter :
      (((k : ℝ) / (2 : ℝ) ^ n) +
          ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) / 2 =
        ((((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))) := by
    rw [pow_succ]
    field_simp [hpow.ne']
    norm_num
    ring
  have hradius :
      (((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - (k : ℝ) / (2 : ℝ) ^ n) / 2 =
        (((2 : ℝ) ^ (n + 1))⁻¹) := by
    rw [pow_succ]
    field_simp [hpow.ne']
    norm_num
  rw [Real.Icc_eq_closedBall, hcenter, hradius]

/-- For a locally integrable function, averages over a sequence of shrinking closed balls
containing a point converge to the function value at almost every point. -/
private theorem aeTendstoAverageClosedBallNat {g : ℝ → ℝ}
    (hg_loc : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, ∀ (w δ : ℕ → ℝ),
      Tendsto δ atTop (𝓝[>] 0) →
      (∀ᶠ n in atTop, x ∈ Metric.closedBall (w n) (1 * δ n)) →
      Tendsto (fun n ↦ ⨍ y in Metric.closedBall (w n) (δ n), g y ∂volume) atTop (𝓝 (g x)) := by
  -- Pin down the indexing filter so the final theorem does not rely on polymorphic inference.
  filter_upwards
      [(IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) (K := (1 : ℝ))
        (f := g) hg_loc)] with x hx w δ hδ hmem
  exact hx (ι := ℕ) (l := atTop) w δ hδ hmem

/-- At a point in a dyadic cell, the dyadic average equals the ambient-Lebesgue average of
the function truncated to the unit interval over the matching closed ball. -/
private theorem dyadicApproximation_eq_closedBallAverage_of_mem {f : ℝ → ℝ} {n : ℕ}
    {k : Fin (2 ^ n)} {x : ℝ} (hx : x ∈ dyadicInterval n k) :
    let g := Set.indicator (Set.Icc (0 : ℝ) 1) f
    dyadicAverage f n x =
      ⨍ y in Metric.closedBall ((((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)))
          (((2 : ℝ) ^ (n + 1))⁻¹), g y ∂volume := by
  -- Package the dyadic closed cell as the closed ball expected by differentiation theory.
  dsimp
  calc
    dyadicAverage f n x =
        ⨍ y in Set.Icc ((k : ℝ) / (2 : ℝ) ^ n) ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
          (Set.indicator (Set.Icc (0 : ℝ) 1) f) y ∂volume := by
      rw [dyadicAverage_apply_of_mem hx,
        dyadicInterval_setAverage_eq_closedCellAverage_indicator (f := f) (n := n) (k := k)]
    _ =
        ⨍ y in Metric.closedBall ((((2 * (k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)))
            (((2 : ℝ) ^ (n + 1))⁻¹), (Set.indicator (Set.Icc (0 : ℝ) 1) f) y ∂volume := by
      rw [dyadicClosedCell_eq_closedBall n k]

/-- For a real function integrable on the closed unit interval, the dyadic interval averages
converge almost everywhere to the original function. -/
theorem ae_tendsto_dyadicAverage {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun n ↦ dyadicAverage f n x) atTop (𝓝 (f x)) := by
  -- Apply Lebesgue differentiation to the truncation extended by zero.
  let g : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) f
  have hg_int : Integrable g volume := by
    -- `hf` is exactly integrability of `f` on the restricted unit interval.
    dsimp [g]
    rw [integrable_indicator_iff measurableSet_Icc]
    simpa [IntegrableOn] using hf
  have hg_loc : LocallyIntegrable g volume := hg_int.locallyIntegrable
  have hdiff :
      ∀ᵐ x ∂volume, ∀ (w δ : ℕ → ℝ),
        Tendsto δ atTop (𝓝[>] 0) →
        (∀ᶠ n in atTop, x ∈ Metric.closedBall (w n) (1 * δ n)) →
        Tendsto (fun n ↦ ⨍ y in Metric.closedBall (w n) (δ n), g y ∂volume) atTop
          (𝓝 (g x)) :=
    aeTendstoAverageClosedBallNat (g := g) hg_loc
  have hmem_Ico : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ico (0 : ℝ) 1 := by
    -- The endpoint `1` has zero Lebesgue measure.
    rw [← restrict_Ico_eq_restrict_Icc (μ := volume) (a := (0 : ℝ)) (b := 1)]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [ae_restrict_of_ae hdiff, hmem_Ico] with x hx_diff hxIco
  have hcell (n : ℕ) : ∃ k : Fin (2 ^ n), x ∈ dyadicInterval n k := by
    apply Set.mem_iUnion.mp
    rwa [iUnion_dyadicInterval_eq_Ico]
  choose kx hx_mem_kx using hcell
  let center : ℕ → ℝ :=
    fun n ↦ (((2 * ((kx n : Fin (2 ^ n)) : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))
  let radius : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ (n + 1))⁻¹
  have hradius : Tendsto radius atTop (𝓝[>] 0) := by
    -- The dyadic radii are the reciprocals of a sequence tending to `+∞`.
    simpa only [radius, Function.comp_def] using
      (tendsto_inv_atTop_nhdsGT_zero.comp <|
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
  have hx_closedBall :
      ∀ᶠ n in atTop, x ∈ Metric.closedBall (center n) (1 * radius n) := by
    -- Each chosen dyadic cell yields a closed ball that still contains `x`.
    exact Eventually.of_forall fun n ↦ by
      have hx_cell : x ∈
          Set.Icc (((kx n : Fin (2 ^ n)) : ℝ) / (2 : ℝ) ^ n)
            (((((kx n : Fin (2 ^ n)) : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
        exact ⟨(hx_mem_kx n).1, (hx_mem_kx n).2.le⟩
      have hx_ball :
          x ∈ Metric.closedBall
              ((((2 * ((kx n : Fin (2 ^ n)) : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)))
              (((2 : ℝ) ^ (n + 1))⁻¹) := by
        rwa [← dyadicClosedCell_eq_closedBall n (kx n)]
      simpa [center, radius, one_mul] using hx_ball
  have hclosedBall :
      Tendsto (fun n ↦ ⨍ y in Metric.closedBall (center n) (radius n), g y ∂volume) atTop
        (𝓝 (g x)) := hx_diff center radius hradius hx_closedBall
  have hrewrite :
      (fun n ↦ dyadicAverage f n x) =ᶠ[atTop]
        fun n ↦ ⨍ y in Metric.closedBall (center n) (radius n), g y ∂volume := by
    -- The dyadic approximation agrees pointwise with the closed-ball average interface.
    exact Eventually.of_forall fun n ↦
      dyadicApproximation_eq_closedBallAverage_of_mem (f := f) (x := x) (k := kx n)
        (hx_mem_kx n)
  have hdyadic : Tendsto (fun n ↦ dyadicAverage f n x) atTop (𝓝 (g x)) := by
    exact Tendsto.congr' hrewrite.symm hclosedBall
  -- On `[0,1)`, the indicator truncation `g` agrees with the original function `f`.
  simpa [g, hxIco.1, hxIco.2.le] using hdyadic

end

end MeasureTheory
