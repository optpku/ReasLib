/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.IdentDistrib
public import ReasLib.Probability.RandomVariableArray
public import ReasLib.Probability.Process.PartialSum

/-!
# Standardized triangular arrays

The standardized array of a sequence puts its first `n + 1` entries in row `n` and
divides each by `√(n + 1)`. Independence passes to each row. A common centered law
gives a centered null array, and a common law of variance one gives row variances
summing to one. For independent entries with a common square-integrable law, each row
sum has the common variance.

The module also forms an array from the termwise sum of two sequences and identifies
its row sum with the corresponding normalized partial sum.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u

noncomputable section

namespace RealRandomVariableArray

variable {Ω : Type u} [MeasurableSpace Ω]

section

variable (Y Z : ℕ → Ω → ℝ)
variable (hY_meas : ∀ n, Measurable (Y n)) (hZ_meas : ∀ n, Measurable (Z n))

/-- The `n`-th row consists of the first `n` sums `Y_k + Z_k`, each scaled by
`(√n)⁻¹`, so its row sum is the normalized sum `n^{-1/2} ∑_{k < n} (Y_k + Z_k)`. -/
@[expose] def standardizedAdd : RealRandomVariableArray Ω :=
  RealRandomVariableArray.mk id
    (fun n i ω ↦ (Y i.1 ω + Z i.1 ω) / Real.sqrt (n : ℝ))
    (fun n i ↦ ((hY_meas i.1).add (hZ_meas i.1)).div_const (Real.sqrt (n : ℝ)))

/-- The entry at `i : Fin n` is the sum of the two coordinates at `i`, divided by `√n`. -/
theorem standardizedAdd_apply (n : ℕ) (i : Fin n) (ω : Ω) :
    standardizedAdd Y Z hY_meas hZ_meas n i ω =
      (Y i.1 ω + Z i.1 ω) / Real.sqrt (n : ℝ) :=
  rfl

/-- Every entry of the standardized sum array of two measurable sequences is measurable. -/
theorem measurable_standardizedAdd_entry (n : ℕ) (i : Fin n) :
    Measurable (standardizedAdd Y Z hY_meas hZ_meas n i) :=
  (standardizedAdd Y Z hY_meas hZ_meas).measurable_entry n i

/-- The `n`-th row sum is the normalized partial sum of the pointwise sum of
the two sequences. -/
theorem rowSum_standardizedAdd
    (n : ℕ) (ω : Ω) :
    (standardizedAdd Y Z hY_meas hZ_meas).rowSum n ω =
      (Real.sqrt (n : ℝ))⁻¹ *
        partialSum (fun k ω' ↦ Y k ω' + Z k ω') n ω := by
  -- Proof comment: unfold the row-sum owner definition and rewrite the `Fin n` sum as `range n`.
  calc
    (standardizedAdd Y Z hY_meas hZ_meas).rowSum n ω
      = ∑ i : Fin n, (Y i.1 ω + Z i.1 ω) * (Real.sqrt (n : ℝ))⁻¹ := by
          rw [RealRandomVariableArray.rowSum_apply]
          exact Finset.sum_congr rfl fun i _ ↦
            div_eq_mul_inv (Y i.1 ω + Z i.1 ω) (Real.sqrt (n : ℝ))
    _ = ∑ x ∈ Finset.range n, (Y x ω + Z x ω) * (Real.sqrt (n : ℝ))⁻¹ := by
          simpa using
            (Fin.sum_univ_eq_sum_range
              (fun x : ℕ ↦ (Y x ω + Z x ω) * (Real.sqrt (n : ℝ))⁻¹) n)
    _ = (Real.sqrt (n : ℝ))⁻¹ * ∑ x ∈ Finset.range n, (Y x ω + Z x ω) := by
          symm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [mul_comm]
    _ = (Real.sqrt (n : ℝ))⁻¹ *
          partialSum (fun k ω' ↦ Y k ω' + Z k ω') n ω := by
          rfl

end

variable (Y : ℕ → Ω → ℝ) (hY_meas : ∀ n, Measurable (Y n))

/-- Row `n` of the standardized triangular array of a measurable sequence consists of its
first `n + 1` coordinates, each divided by `√(n + 1)`. -/
@[expose] def standardized : RealRandomVariableArray Ω :=
  RealRandomVariableArray.mk (fun n ↦ n + 1)
    (fun n i ω ↦ Y i.1 ω / Real.sqrt (n + 1 : ℝ))
    (fun n i ↦ (hY_meas i.1).div_const (Real.sqrt (n + 1 : ℝ)))

-- Proof sketch: unfold `standardized` and read off the defining formula.
/-- The standardized array entry is the `i`-th coordinate divided by `√(n + 1)`. -/
theorem standardized_apply (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    (standardized Y hY_meas).entry n i ω = Y i.1 ω / Real.sqrt (n + 1 : ℝ) := rfl

-- Proof sketch: use the measurable-entry field of the owner array.
/-- The entries of the standardized triangular array of a measurable sequence are measurable. -/
theorem measurable_standardized_entry (n : ℕ) (i : Fin (n + 1)) :
    Measurable ((standardized Y hY_meas).entry n i) :=
  (standardized Y hY_meas).measurable_entry n i

variable {Y hY_meas}
variable {P : Measure Ω}

-- Proof sketch: each row is the finite restriction of the independent family `Y`, scaled by the
-- row-constant `√(n + 1)`.
/-- Every row of the standardized array of an independent sequence is an independent finite family. -/
theorem isIndependent_standardized
    (hY_indep : iIndepFun Y P) :
    IsIndependent (standardized Y hY_meas) P := by
  refine ⟨fun n ↦ ?_⟩
  -- Restrict the independent sequence to the current finite row, then scale each coordinate.
  let hrow : iIndepFun (fun i : Fin (n + 1) ↦ Y i.1) P :=
    hY_indep.precomp Fin.val_injective
  let g : Fin (n + 1) → ℝ → ℝ := fun _ x ↦ x / Real.sqrt (n + 1 : ℝ)
  have hg : ∀ i, Measurable (g i) := by
    intro i
    simpa [g] using measurable_id.div_const (Real.sqrt (n + 1 : ℝ))
  exact hrow.comp g hg

variable [IsProbabilityMeasure P]

-- Proof sketch: identical distribution transfers centeredness from `Y 0` to every coordinate, and
-- scaling by the deterministic constant `√(n + 1)` preserves mean zero.
/-- If the coordinates of a sequence have a common centered law, its standardized array is centered. -/
theorem isCentered_standardized
    (hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY_centered : _root_.IsCentered (Y 0) P) :
    IsCentered (standardized Y hY_meas) P := by
  refine ⟨fun n i ↦ ?_⟩
  rcases hY_centered with ⟨hY0_int, hY0_mean⟩
  have hYi_int : Integrable (Y i.1) P := (hY_ident i.1).integrable_iff.2 hY0_int
  have hYi_mean : P[Y i.1] = 0 := by
    rw [(hY_ident i.1).integral_eq, hY0_mean]
  -- Divide the centered coordinate by the deterministic row scale.
  refine ⟨?_, ?_⟩
  · exact hYi_int.div_const (Real.sqrt (n + 1 : ℝ))
  · -- Rewrite the entry integral through the deterministic row scaling.
    calc
      ∫ ω, (standardized Y hY_meas).entry n i ω ∂P
        = ∫ ω, Y i.1 ω / Real.sqrt (n + 1 : ℝ) ∂P := by
            rfl
      _ = (∫ ω, Y i.1 ω ∂P) / Real.sqrt (n + 1 : ℝ) := by
            rw [integral_div]
      _ = 0 := by simp [hYi_mean]

/-- Each standardized entry has the common variance scaled by
`(n + 1)⁻¹`. -/
lemma variance_standardized_entry
    (hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (n : ℕ) (i : Fin (n + 1)) :
    Var[(standardized Y hY_meas).entry n i; P] = Var[Y 0; P] / (n + 1 : ℝ) := by
  have hsq : (Real.sqrt (n + 1 : ℝ)) ^ 2 = (n + 1 : ℝ) := by
    rw [Real.sq_sqrt]
    positivity
  -- Rewrite the entry as a scalar multiple and use variance scaling plus identical distribution.
  calc
    Var[(standardized Y hY_meas).entry n i; P]
        = Var[Y i.1; P] * (Real.sqrt (n + 1 : ℝ))⁻¹ ^ 2 := by
            rw [show ((standardized Y hY_meas).entry n i) =
                fun ω ↦ Y i.1 ω * (Real.sqrt (n + 1 : ℝ))⁻¹ by
                  ext ω
                  simp [standardized_apply, div_eq_mul_inv]]
            rw [variance_mul_const]
    _ = Var[Y i.1; P] / (n + 1 : ℝ) := by
          rw [div_eq_mul_inv, inv_pow, hsq]
    _ = Var[Y 0; P] / (n + 1 : ℝ) := by
          rw [(hY_ident i.1).variance_eq]

-- Proof sketch: identical distribution gives each row entry the variance of `Y 0` scaled by
-- `(n + 1)⁻¹`, so the row-variance sum is `1`.
/-- If the coordinates of a sequence have a common law of variance `1`, its standardized array
is normed. -/
theorem isNormed_standardized
    (hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY_var : Var[Y 0; P] = 1) :
    IsNormed (standardized Y hY_meas) P := by
  have hY0_memLp_two : MemLp (Y 0) 2 P := by
    refine memLp_two_of_variance_ne_zero (hY_meas 0).aestronglyMeasurable ?_
    linarith
  refine ⟨?_, ?_⟩
  · intro n i
    have hYi_memLp_two : MemLp (Y i.1) 2 P := (hY_ident i.1).memLp_iff.2 hY0_memLp_two
    change MemLp (fun ω ↦ Y i.1 ω / Real.sqrt (n + 1 : ℝ)) 2 P
    simpa only [div_eq_mul_inv] using
      hYi_memLp_two.mul_const ((Real.sqrt (n + 1 : ℝ))⁻¹)
  · intro n
    -- Sum the constant entry variances across the `n + 1` coordinates.
    calc
      ∑ i : Fin ((standardized Y hY_meas).rowLength n),
          Var[(standardized Y hY_meas).entry n i; P]
        = ∑ i : Fin (n + 1), Var[Y 0; P] / (n + 1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simpa [standardized] using
              variance_standardized_entry (Y := Y) (hY_meas := hY_meas)
                (P := P) hY_ident n i
      _ = (n + 1 : ℝ) * (Var[Y 0; P] / (n + 1 : ℝ)) := by
            simp
      _ = 1 := by
            have hn : (n + 1 : ℝ) ≠ 0 := by positivity
            rw [hY_var]
            field_simp [hn]

/-- For an independent sequence with a common square-integrable law, each standardized row sum
has the common variance. -/
lemma variance_standardized_rowSum
    (hY_indep : iIndepFun Y P)
    (hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY0_memLp_two : MemLp (Y 0) 2 P)
    (n : ℕ) :
    Var[(standardized Y hY_meas).rowSum n; P] = Var[Y 0; P] := by
  let A := standardized Y hY_meas
  have hA_indep : IsIndependent A P := isIndependent_standardized
    (Y := Y) (hY_meas := hY_meas) (P := P) hY_indep
  have hA_memLp_two : ∀ i : Fin (A.rowLength n), MemLp (A.entry n i) 2 P := by
    intro i
    have hYi_memLp_two : MemLp (Y i.1) 2 P := (hY_ident i.1).memLp_iff.2 hY0_memLp_two
    change MemLp (fun ω ↦ Y i.1 ω / Real.sqrt (n + 1 : ℝ)) 2 P
    simpa only [div_eq_mul_inv] using
      hYi_memLp_two.mul_const ((Real.sqrt (n + 1 : ℝ))⁻¹)
  have hPairwise :
      Set.Pairwise (↑(Finset.univ : Finset (Fin (A.rowLength n))))
        (fun i j ↦ A.entry n i ⟂ᵢ[P] A.entry n j) := by
    intro i _ j _ hij
    exact (hA_indep.rowwise n).indepFun hij
  calc
    Var[A.rowSum n; P] = ∑ i : Fin (A.rowLength n), Var[A.entry n i; P] := by
      simpa [RealRandomVariableArray.rowSum] using
        ProbabilityTheory.IndepFun.variance_sum
          (μ := P) (X := fun i : Fin (A.rowLength n) ↦ A.entry n i) (s := Finset.univ)
          (hs := fun i _ ↦ hA_memLp_two i) hPairwise
    _ = ∑ i : Fin (n + 1), Var[Y 0; P] / (n + 1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simpa [A] using
            variance_standardized_entry (Y := Y) (hY_meas := hY_meas)
              (P := P) hY_ident n i
    _ = (n + 1 : ℝ) * (Var[Y 0; P] / (n + 1 : ℝ)) := by simp
    _ = Var[Y 0; P] := by
          have hn : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hn]

-- Proof sketch: the tail event for any row entry is `|Y i| > ε √(n + 1)`; by identical
-- distribution this does not depend on `i`, and the threshold tends to infinity with `n`.
/-- If the coordinates of a sequence have a common centered law, its standardized array is null. -/
theorem isNull_standardized
    (hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY_centered : _root_.IsCentered (Y 0) P) :
    IsNull (standardized Y hY_meas) P := by
  let A := standardized Y hY_meas
  refine
    { toIsCentered := isCentered_standardized (Y := Y) (hY_meas := hY_meas)
        (P := P) hY_ident hY_centered
      asymptotically_negligible := ?_ }
  intro ε hε
  let S : ℕ → Set Ω := fun n ↦ {ω | ε < |Y 0 ω / Real.sqrt (n + 1 : ℝ)|}
  have hS_meas : ∀ n, MeasurableSet (S n) := by
    intro n
    dsimp [S]
    measurability
  have htail_zero : Tendsto (fun n ↦ P (S n)) atTop (nhds 0) := by
    have hCastSucc : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop := by
      simpa [Nat.cast_add] using
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    have hlim : ∀ ω, ∀ᶠ n in atTop, ω ∈ S n ↔ ω ∈ (∅ : Set Ω) := by
      intro ω
      have hsqrt :
          Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ)) atTop atTop := by
        exact Real.tendsto_sqrt_atTop.comp hCastSucc
      have hinv :
          Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (nhds 0) := by
        exact tendsto_inv_atTop_zero.comp hsqrt
      have hscaled :
          Tendsto (fun n : ℕ ↦ Y 0 ω / Real.sqrt (n + 1 : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm] using hinv.mul_const (Y 0 ω)
      have hsmall :
          ∀ᶠ n : ℕ in atTop, Y 0 ω / Real.sqrt (n + 1 : ℝ) ∈ Set.Ioo (-ε) ε := by
        have hneg : -ε < (0 : ℝ) := by linarith
        exact hscaled.eventually (Ioo_mem_nhds hneg hε)
      filter_upwards [hsmall] with n hn
      have hnot : ¬ ε < |Y 0 ω / Real.sqrt (n + 1 : ℝ)| := by
        have habs : |Y 0 ω / Real.sqrt (n + 1 : ℝ)| < ε := by
          simpa [Set.mem_Ioo, abs_lt] using hn
        exact not_lt.mpr habs.le
      simp [S, hnot]
    simpa using
      MeasureTheory.tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure
        (L := atTop) (μ := P) (As := S) (A := (∅ : Set Ω)) hS_meas hlim
  have hsup_eq :
      (fun n ↦ ⨆ i : Fin (A.rowLength n), P {ω | ε < |A.entry n i ω|}) = fun n ↦ P (S n) := by
    funext n
    change (⨆ i : Fin (n + 1), P {ω | ε < |A.entry n i ω|}) = P (S n)
    have hterm :
        ∀ i : Fin (n + 1), P {ω | ε < |A.entry n i ω|} = P (S n) := by
      intro i
      have hident :
          IdentDistrib (fun ω ↦ A.entry n i ω)
            (fun ω ↦ Y 0 ω / Real.sqrt (n + 1 : ℝ)) P P := by
        simpa [A, standardized_apply] using
          (hY_ident i.1).div_const (Real.sqrt (n + 1 : ℝ))
      have habs :
          IdentDistrib (fun ω ↦ |A.entry n i ω|)
            (fun ω ↦ |Y 0 ω / Real.sqrt (n + 1 : ℝ)|) P P := by
        exact hident.comp continuous_abs.measurable
      exact habs.measure_mem_eq measurableSet_Ioi
    simp [hterm]
  change Tendsto (fun n ↦ ⨆ i : Fin (A.rowLength n), P {ω | ε < |A.entry n i ω|}) atTop (nhds 0)
  simpa [hsup_eq] using htail_zero

end RealRandomVariableArray
