/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.DyadicIncrements
public import ReasLib.Probability.Process.Kolmogorov
public import Mathlib.MeasureTheory.Measure.Real
import ReasLib.MeasureTheory.Integral.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic tail bounds under the Kolmogorov condition

The finite-interval Kolmogorov increment bound gives tail estimates for the error
of right dyadic sampling and for increments between adjacent mesh points. A
union bound over each mesh controls the event that some adjacent increment
exceeds `2 ^ (-n * q)`. The real masses of these events decay geometrically and
are summable when `q < β / α`, where `α` is the moment order and `1 + β` is the
time exponent.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory TimePartition
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For a finite-horizon Kolmogorov process, the real mass of the weak distance tail between
the clipped right dyadic approximation and the value at `t ≤ T` is bounded by the moment
majorant divided by the positive threshold to the power `α`. -/
lemma measureReal_clippedDyadicCeilPoint_dist_ge_le
    {X : NNReal → Ω → ℝ} {T α β C : ℝ≥0} {t : NNReal} {n : ℕ} {ε : ℝ}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (htT : t ≤ T)
    (hε : 0 < ε) :
    μ.real {ω | ε ≤ dist (X (clippedDyadicCeilPoint T n t) ω) (X t ω)} ≤
      C * dist (clippedDyadicCeilPoint T n t) t ^ (1 + (β : ℝ)) / ε ^ (α : ℝ) := by
  let s := clippedDyadicCeilPoint T n t
  have hs_mem : s ∈ Set.Icc (0 : NNReal) T := clippedDyadicCeilPoint_mem_Icc T n t
  have ht_mem : t ∈ Set.Icc (0 : NNReal) T := by simpa using htT
  have hαpos : 0 < (α : ℝ) := by exact_mod_cast h.alpha_pos
  have hβpow : 0 ≤ 1 + (β : ℝ) := by positivity
  have hmeas :
      AEMeasurable (fun ω ↦ edist (X s ω) (X t ω) ^ (α : ℝ)) μ :=
    ((h.isKolmogorovProcess.measurable_edist
      (s := ⟨s, hs_mem⟩) (t := ⟨t, ht_mem⟩)).aemeasurable).pow_const (α : ℝ)
  -- The clipped point and the target time both lie in the interval of the moment bound.
  have hlintegral :
      ∫⁻ ω, edist (X s ω) (X t ω) ^ (α : ℝ) ∂μ ≤
        ENNReal.ofReal (C * dist s t ^ (1 + (β : ℝ))) := by
    calc
      ∫⁻ ω, edist (X s ω) (X t ω) ^ (α : ℝ) ∂μ
          ≤ (C : ℝ≥0∞) * edist s t ^ (1 + (β : ℝ)) :=
            h.increment_lintegral_le htT hs_mem.2
      _ = ENNReal.ofReal (C * dist s t ^ (1 + (β : ℝ))) := by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβpow]
        simp [ENNReal.ofReal_mul]
  exact measureReal_dist_ge_le_of_lintegral_edist_rpow_le
    hαpos hε (by positivity) hmeas hlintegral

/-- For a finite-horizon Kolmogorov process, the real mass of a strict threshold exceedance
on an adjacent clipped dyadic edge before the cutoff is bounded by the Kolmogorov moment
majorant for the dyadic mesh divided by the threshold to the power `α`. -/
lemma measureReal_dyadicAdjacentIncrement_gt_threshold_le
    {X : NNReal → Ω → ℝ} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    {n k : ℕ} (_hk : k < dyadicCutoff T n) :
    μ.real
      {ω | dyadicStepThreshold q n <
        dist (X (clippedDyadicPoint T n (k + 1)) ω) (X (clippedDyadicPoint T n k) ω)} ≤
      C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) /
        ((dyadicStepThreshold q n) ^ (α : ℝ)) := by
  let s := clippedDyadicPoint T n k
  let t := clippedDyadicPoint T n (k + 1)
  let M : ℝ := C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ)))
  have hs : s ∈ Set.Icc (0 : NNReal) T := by
    simpa [s] using clippedDyadicPoint_mem_Icc T n k
  have ht : t ∈ Set.Icc (0 : NNReal) T := by
    simpa [t] using clippedDyadicPoint_mem_Icc T n (k + 1)
  have hαpos : 0 < (α : ℝ) := by
    exact_mod_cast h.alpha_pos
  have hβpow_pos : 0 < 1 + (β : ℝ) := by
    have hβpos : 0 < (β : ℝ) := by
      exact_mod_cast h.beta_pos
    linarith
  have hδpos : 0 < dyadicStepThreshold q n := by
    unfold dyadicStepThreshold
    positivity
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hmeas :
      AEMeasurable (fun ω ↦ edist (X t ω) (X s ω) ^ (α : ℝ)) μ := by
    -- Proof comment: measurability comes from the owner API for fixed increments on `[0,T]`.
    exact
      ((h.isKolmogorovProcess.measurable_edist
        (s := ⟨t, ht⟩) (t := ⟨s, hs⟩)).aemeasurable).pow_const (α : ℝ)
  have hmesh :
      edist t s ^ (1 + (β : ℝ)) ≤
        ENNReal.ofReal ((((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ)))) := by
    have hdist : dist t s ≤ (1 : ℝ) / (2 : ℝ) ^ n :=
      dist_clippedDyadicPoint_succ_le_mesh T n k
    have hdist_enn :
        edist t s ≤ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n) := by
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist
    have hpow :
        edist t s ^ (1 + (β : ℝ)) ≤
          (ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n)) ^ (1 + (β : ℝ)) :=
      ENNReal.rpow_le_rpow hdist_enn hβpow_pos.le
    calc
      edist t s ^ (1 + (β : ℝ))
          ≤ (ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n)) ^ (1 + (β : ℝ)) := hpow
      _ = ENNReal.ofReal (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg
              (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n) hβpow_pos.le]
  have hlintegral :
      ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ ≤ ENNReal.ofReal M := by
    calc
      ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ
          ≤ (C : ℝ≥0∞) * edist t s ^ (1 + (β : ℝ)) := by
            simpa [s, t] using h.increment_lintegral_le (s := s) (t := t) hs.2 ht.2
      _ ≤ (C : ℝ≥0∞) *
            ENNReal.ofReal ((((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ)))) := by
              gcongr
      _ = ENNReal.ofReal M := by
            simp [M, ENNReal.ofReal_mul]
  -- Apply Markov's inequality for the strict distance tail to the adjacent increment.
  simpa [s, t, M] using
    measureReal_dist_gt_le_of_lintegral_edist_rpow_le
      (μ := μ)
      (Y := fun ω ↦ X t ω)
      (Z := fun ω ↦ X s ω)
      (α := α)
      (δ := dyadicStepThreshold q n)
      (M := M)
      hαpos
      hδpos
      hM_nonneg
      hmeas
      hlintegral

/-- For a finite-horizon Kolmogorov process, the real mass of a bad dyadic row is bounded
by the sum of the adjacent-edge tail bounds over the row cutoff. -/
lemma measureReal_dyadicRowBadEvent_le_unionBound
    {X : NNReal → Ω → ℝ} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (n : ℕ) :
    μ.real (ProbabilityTheory.dyadicRowBadEvent (X := X) T q n) ≤
      (Finset.range (dyadicCutoff T n)).sum (fun _ ↦
        C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) /
          ((dyadicStepThreshold q n) ^ (α : ℝ))) := by
  let edgeEvent : ℕ → Set Ω := fun k ↦
    {ω | dyadicStepThreshold q n <
      dist (X (clippedDyadicPoint T n (k + 1)) ω) (X (clippedDyadicPoint T n k) ω)}
  have hunion :
      ProbabilityTheory.dyadicRowBadEvent (X := X) T q n =
        ⋃ k ∈ Finset.range (dyadicCutoff T n), edgeEvent k := by
    ext ω
    simp [ProbabilityTheory.dyadicRowBadEvent, edgeEvent]
  -- Proof comment: summing the finitely many adjacent-edge bad events gives the whole row-bad
  -- event.
  rw [hunion]
  calc
    μ.real (⋃ k ∈ Finset.range (dyadicCutoff T n), edgeEvent k)
        ≤ ∑ k ∈ Finset.range (dyadicCutoff T n), μ.real (edgeEvent k) :=
          MeasureTheory.measureReal_biUnion_finset_le (Finset.range (dyadicCutoff T n)) edgeEvent
    _ ≤ ∑ k ∈ Finset.range (dyadicCutoff T n),
          C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) /
            ((dyadicStepThreshold q n) ^ (α : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro k hk_range
          exact measureReal_dyadicAdjacentIncrement_gt_threshold_le
            (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q)
            h (_hk := Finset.mem_range.mp hk_range)

/-- For a finite-horizon Kolmogorov process and `β - α q > 0`, the real masses of bad
dyadic rows are bounded geometrically with coefficient `⌈T⌉ * C` and ratio `2 ^ (α * q - β)`. -/
lemma measureReal_dyadicRowBadEvent_le_geometric
    {X : NNReal → Ω → ℝ} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (_hgap : 0 < (β : ℝ) - (α : ℝ) * q)
    (n : ℕ) :
    μ.real (ProbabilityTheory.dyadicRowBadEvent (X := X) T q n) ≤
      ((Nat.ceil (T : ℝ) : ℝ) * C) * ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n := by
  let mesh : ℝ := (1 : ℝ) / (2 : ℝ) ^ n
  let threshold : ℝ := dyadicStepThreshold q n
  have hbase :
      μ.real (ProbabilityTheory.dyadicRowBadEvent (X := X) T q n) ≤
        (dyadicCutoff T n : ℝ) *
          (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := by
    calc
      μ.real (ProbabilityTheory.dyadicRowBadEvent (X := X) T q n)
          ≤ (Finset.range (dyadicCutoff T n)).sum (fun _ ↦
              C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := by
            simpa [mesh, threshold] using
              measureReal_dyadicRowBadEvent_le_unionBound
                (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q) h n
      _ = (dyadicCutoff T n : ℝ) *
            (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := by
            simp
  have hmesh_eq :
      mesh = (2 : ℝ) ^ (-(n : ℝ)) := by
    calc
      mesh = (1 / 2 : ℝ) ^ n := by
        dsimp [mesh]
        simp [one_div]
      _ = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [dyadicMesh_eq_halfPow]
  have hratio :
      C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ)) =
        C * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n := by
    have hthreshold_eq :
        threshold = (2 : ℝ) ^ (-((q : ℝ) * n)) := by
      rfl
    have hnum :
        mesh ^ (1 + (β : ℝ)) = (2 : ℝ) ^ ((-(n : ℝ)) * (1 + (β : ℝ))) := by
      rw [hmesh_eq, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    have hden :
        threshold ^ (α : ℝ) = (2 : ℝ) ^ ((-((q : ℝ) * n)) * (α : ℝ)) := by
      rw [hthreshold_eq, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    have hquot :
        mesh ^ (1 + (β : ℝ)) / (threshold ^ (α : ℝ)) =
          (2 : ℝ) ^ (((-(n : ℝ)) * (1 + (β : ℝ))) - ((-((q : ℝ) * n)) * (α : ℝ))) := by
      rw [hnum, hden, ← Real.rpow_sub zero_lt_two]
    calc
      C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))
          = C * (mesh ^ (1 + (β : ℝ)) / (threshold ^ (α : ℝ))) := by ring
      _ = C *
            (2 : ℝ) ^ (((-(n : ℝ)) * (1 + (β : ℝ))) - ((-((q : ℝ) * n)) * (α : ℝ))) := by
              rw [hquot]
      _ = C * (2 : ℝ) ^ (((α : ℝ) * q - (1 + (β : ℝ))) * n) := by
            congr 2
            ring
      _ = C * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n := by
            rw [← Real.rpow_natCast, Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
  have hcutoff :
      (dyadicCutoff T n : ℝ) = (Nat.ceil (T : ℝ) : ℝ) * (2 : ℝ) ^ n := by
    unfold dyadicCutoff
    simp [Nat.cast_mul, Nat.cast_pow]
  have hfinal :
      (dyadicCutoff T n : ℝ) *
          (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) =
        ((Nat.ceil (T : ℝ) : ℝ) * C) * ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n := by
    rw [hcutoff, hratio]
    calc
      ((Nat.ceil (T : ℝ) : ℝ) * (2 : ℝ) ^ n) *
          (C * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n)
          = ((Nat.ceil (T : ℝ) : ℝ) * C) *
              ((2 : ℝ) ^ n * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n) := by
                ring
      _ = ((Nat.ceil (T : ℝ) : ℝ) * C) *
            ((((2 : ℝ) ^ (1 : ℝ)) *
                (2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n) := by
              rw [show (2 : ℝ) ^ n = ((2 : ℝ) ^ (1 : ℝ)) ^ n by simp, ← mul_pow]
      _ = ((Nat.ceil (T : ℝ) : ℝ) * C) *
            (((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n) := by
              congr 2
              rw [← Real.rpow_add zero_lt_two]
              congr 1
              ring
  -- Proof comment: the row union bound collapses to one geometric factor in `n`.
  calc
    μ.real (ProbabilityTheory.dyadicRowBadEvent (X := X) T q n)
        ≤ (dyadicCutoff T n : ℝ) *
            (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := hbase
    _ = ((Nat.ceil (T : ℝ) : ℝ) * C) * ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n := hfinal

/-- For a finite-horizon Kolmogorov process, the real masses of bad dyadic rows are
summable when the threshold exponent satisfies `q < β / α`. -/
lemma summable_measureReal_dyadicRowBadEvent
    {X : NNReal → Ω → ℝ} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (hq : (q : ℝ) < β / α) :
    Summable (fun n : ℕ ↦ μ.real (ProbabilityTheory.dyadicRowBadEvent (X := X) T q n)) := by
  have hαpos : 0 < (α : ℝ) := by
    exact_mod_cast h.alpha_pos
  have hgap : 0 < (β : ℝ) - (α : ℝ) * q := by
    have hmul_lt : (q : ℝ) * α < β := by
      exact (lt_div_iff₀ hαpos).mp hq
    nlinarith [hmul_lt]
  let ρ : ℝ := (2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρ_lt_one : ρ < 1 := by
    dsimp [ρ]
    have hexp_neg : ((α : ℝ) * q - (β : ℝ)) < 0 := by
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) hexp_neg
  have hgeom :
      Summable (fun n : ℕ ↦ ((Nat.ceil (T : ℝ) : ℝ) * C) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left ((Nat.ceil (T : ℝ) : ℝ) * C)
  refine Summable.of_nonneg_of_le ?_ ?_ hgeom
  · intro n
    exact MeasureTheory.measureReal_nonneg
  · intro n
    simpa [ρ] using
      measureReal_dyadicRowBadEvent_le_geometric
        (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q) h hgap n

end ProbabilityTheory
