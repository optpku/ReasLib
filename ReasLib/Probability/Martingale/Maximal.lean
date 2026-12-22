/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Probability.Martingale.Basic
import ReasLib.Probability.Martingale.DoobDecomposition

/-!
# Maximal inequalities for discrete-time martingales

The module bounds the measure of a threshold crossing by the running maximum
of a real submartingale. It also bounds the tails of the running maximum of
the absolute values for real submartingales and supermartingales using the
initial and terminal absolute moments.

For a martingale or a nonnegative submartingale, Doob's inequality bounds the
`p`-th moment of the absolute running maximum by the terminal absolute moment
times `(p / (p - 1))^p` for `p > 1`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open Finset

universe u

variable {Ω : Type u}

section

variable [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕ mΩ}
variable {X : ℕ → Ω → ℝ}

/-- On a finite measure space, let `X` be a real-valued submartingale indexed by `ℕ`, and let `A`
be the event that its running maximum from time `0` through `n` reaches the strictly positive
threshold `threshold`. The product `threshold * μ.real A` is at most the integral of `X n` over
`A`, which in turn is at most the integral of `|X n|` over `A`. -/
public theorem submartingale_maximal_event_expectation_bounds
    (hX : Submartingale X ℱ μ) (n : ℕ) {threshold : ℝ}
    (hthreshold : 0 < threshold) :
    threshold *
        μ.real {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω} ≤
      ∫ ω in {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω},
        X n ω ∂μ ∧
    ∫ ω in {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω},
        X n ω ∂μ ≤
      ∫ ω in {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω},
        |X n ω| ∂μ := by
  let A : Set Ω := {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω}
  let τ : Ω → ℕ := fun ω ↦ hittingBtwn X {y : ℝ | threshold ≤ y} 0 n ω
  let τs : Ω → ℕ∞ := fun ω ↦ (τ ω : ℕ∞)
  have hA : MeasurableSet A := by
    exact measurableSet_le measurable_const <|
      measurable_range_sup'' fun k _ ↦ (hX.stronglyMeasurable k).measurable.le (ℱ.le k)
  have hτ : IsStoppingTime ℱ τs :=
    hX.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Ici
  have hτ_le : ∀ ω, τs ω ≤ n := by
    intro ω
    have hω : hittingBtwn X {y : ℝ | threshold ≤ y} 0 n ω ≤ n := hittingBtwn_le ω
    change ((τ ω : ℕ∞) ≤ n)
    exact_mod_cast hω
  have hstopped_integrable := hX.integrable_stoppedValue hτ hτ_le
  have hleft_stopped :
      threshold * μ.real A ≤ ∫ ω in A, stoppedValue X τs ω ∂μ := by
    refine setIntegral_ge_of_const_le_real hA (measure_ne_top μ A) ?_
      hstopped_integrable.integrableOn
    intro ω hω
    change threshold ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k ω) at hω
    simp_rw [le_sup'_iff, mem_range, Nat.lt_succ_iff] at hω
    change stoppedValue X τs ω ∈ Set.Ici threshold
    apply stoppedValue_hittingBtwn_mem
    simpa only [Set.mem_Icc, zero_le, true_and, Set.mem_Ici] using hω
  have hcomplement_eq :
      ∫ ω in Aᶜ, stoppedValue X τs ω ∂μ = ∫ ω in Aᶜ, X n ω ∂μ := by
    apply setIntegral_congr_fun hA.compl
    intro ω hω
    change ¬ threshold ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k ω) at hω
    have hτ_eq_nat : τ ω = n := by
      classical
      simp only [τ, hittingBtwn, Set.mem_ofPred_eq, ite_eq_right_iff, forall_exists_index, and_imp]
      intro m hm hmthreshold
      exact False.elim <| hω <|
        (le_sup'_iff _).2 ⟨m, mem_range.2 (Nat.lt_succ_of_le hm.2), hmthreshold⟩
    have hτ_eq : τs ω = n := by
      change ((τ ω : ℕ∞) = n)
      exact_mod_cast hτ_eq_nat
    simp [stoppedValue, hτ_eq]
  have hstopped_le_terminal :
      ∫ ω in A, stoppedValue X τs ω ∂μ ≤ ∫ ω in A, X n ω ∂μ := by
    have hmono : μ[stoppedValue X τs] ≤ μ[X n] := by
      rw [← stoppedValue_const X n]
      exact hX.expected_stoppedValue_mono hτ (isStoppingTime_const ℱ n) hτ_le
        (N := n) (fun _ ↦ le_rfl)
    rw [← integral_add_compl hA hstopped_integrable, ← integral_add_compl hA (hX.integrable n),
      hcomplement_eq] at hmono
    exact le_of_add_le_add_right hmono
  constructor
  · exact hleft_stopped.trans hstopped_le_terminal
  · refine setIntegral_mono_on
      (hX.integrable n).integrableOn (hX.integrable n).norm.integrableOn hA ?_
    intro ω _
    exact le_abs_self (X n ω)

end

namespace MeasureTheory

/-- The absolute running maximum of a real process from time zero through time `n`. -/
@[expose] public noncomputable def absRunningMax (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ |X k ω|)

/-- The absolute running maximum is the finite supremum of the absolute values through time `n`. -/
public theorem absRunningMax_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    absRunningMax X n ω = (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ |X k ω|) :=
  rfl

/-- Negating a real process preserves its absolute running maximum at every time and sample. -/
public theorem absRunningMax_neg (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    absRunningMax (-X) n ω = absRunningMax X n ω := by
  -- Each term of the finite supremum is unchanged because `|-(X k ω)| = |X k ω|`.
  simp only [absRunningMax_apply, Pi.neg_apply, abs_neg]

/-- At each time `k ≤ n`, the absolute value is bounded by the absolute running maximum. -/
public theorem abs_le_absRunningMax (X : ℕ → Ω → ℝ) (ω : Ω) {k n : ℕ} (hk : k ≤ n) :
    |X k ω| ≤ absRunningMax X n ω := by
  rw [absRunningMax_apply]
  exact Finset.le_sup' (f := fun j ↦ |X j ω|) (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- A threshold is reached by the absolute running maximum exactly when an absolute value
at some time through `n` reaches the threshold. -/
public theorem le_absRunningMax_iff (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {threshold : ℝ} :
    threshold ≤ absRunningMax X n ω ↔ ∃ k ≤ n, threshold ≤ |X k ω| := by
  simp only [absRunningMax_apply, le_sup'_iff, mem_range, Nat.lt_succ_iff]

section

variable {m0 : MeasurableSpace Ω}

/-- The absolute running maximum through time `n` is measurable if each slice through time
`n` is measurable. -/
public theorem measurable_absRunningMax {X : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ k ≤ n, Measurable (X k)) : Measurable (absRunningMax X n) := by
  change Measurable (fun ω ↦ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ |X k ω|))
  exact Finset.measurable_range_sup'' (f := fun k ω ↦ |X k ω|) (fun k hk ↦ (hX k hk).abs)

variable {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {X : ℕ → Ω → ℝ}

omit [IsFiniteMeasure μ] in
/-- Almost surely, the absolute running maximum of a real submartingale is at most the
absolute running maximum of its martingale part plus its terminal predictable part. -/
private lemma absRunningMax_le_martingalePart_add_predictablePart
    (hX : Submartingale X ℱ μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, absRunningMax X n ω ≤
      absRunningMax (martingalePart X ℱ μ) n ω + predictablePart X ℱ μ n ω := by
  -- Apply the Doob decomposition pointwise and use monotonicity of the predictable part.
  filter_upwards [hX.monotone_predictablePart] with ω hω
  rw [absRunningMax_apply X]
  refine Finset.sup'_le nonempty_range_add_one (fun k ↦ |X k ω|) fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hA_nonneg : 0 ≤ predictablePart X ℱ μ k ω := by
    simpa [predictablePart_zero] using hω (Nat.zero_le k)
  have hdecomp : X k ω = martingalePart X ℱ μ k ω + predictablePart X ℱ μ k ω := by
    simpa only [Pi.add_apply] using
      (congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) k) ω).symm
  calc
    |X k ω| = |martingalePart X ℱ μ k ω + predictablePart X ℱ μ k ω| := by rw [hdecomp]
    _ ≤ |martingalePart X ℱ μ k ω| + predictablePart X ℱ μ k ω := by
      simpa only [abs_of_nonneg hA_nonneg] using
        (abs_add_le (martingalePart X ℱ μ k ω) (predictablePart X ℱ μ k ω))
    _ ≤ absRunningMax (martingalePart X ℱ μ) n ω + predictablePart X ℱ μ n ω :=
      add_le_add (abs_le_absRunningMax (martingalePart X ℱ μ) ω hk_le) (hω hk_le)

/-- For a real submartingale under a finite measure and a positive threshold `c`, the product
of `c` and the real measure of the absolute running-maximum event through time `n` is bounded by
four times the initial absolute integral plus six times the terminal absolute integral. -/
public theorem Submartingale.absRunningMax_tail_bound_real
    (hX : Submartingale X ℱ μ) (n : ℕ) (c : NNReal) (hc : 0 < c) :
    (c : ℝ) * μ.real {ω | (c : ℝ) ≤ absRunningMax X n ω} ≤
      4 * μ[fun ω ↦ |X 0 ω|] + 6 * μ[fun ω ↦ |X n ω|] := by
  let M : ℕ → Ω → ℝ := martingalePart X ℱ μ
  let A : ℕ → Ω → ℝ := predictablePart X ℱ μ
  let E : Set Ω := {ω | (c : ℝ) ≤ absRunningMax X n ω}
  let EM : Set Ω := {ω | (c : ℝ) / 2 ≤ absRunningMax M n ω}
  let EA : Set Ω := {ω | (c : ℝ) / 2 ≤ A n ω}
  have hc_real : 0 < (c : ℝ) := by exact_mod_cast hc
  have hhalf_pos : 0 < (c : ℝ) / 2 := by positivity
  have hM : Martingale M ℱ μ := martingale_martingalePart hX.stronglyAdapted hX.integrable
  have hM_abs : Submartingale (fun i ω ↦ |M i ω|) ℱ μ := hM.submartingale_abs
  have hA_nonneg : 0 ≤ᵐ[μ] fun ω ↦ A n ω := by
    filter_upwards [hX.predictablePart_nonneg] with ω hω
    exact hω n
  have hA_eq : (fun ω ↦ A n ω) = X n - M n := by
    -- Proof comment: rewrite the terminal predictable part through the Doob decomposition.
    funext ω
    have hω := congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) n) ω
    exact eq_sub_iff_add_eq.mpr (by simpa [M, A, Pi.add_apply, add_comm] using hω)
  have hA_int : Integrable (fun ω ↦ A n ω) μ := by
    -- Proof comment: integrability of the predictable part follows from the integrability of `X_n`
    -- and the martingale part.
    rw [hA_eq]
    simpa [Pi.sub_apply] using (hX.integrable n).sub (hM.integrable n)
  have hM_abs_int : Integrable (fun ω ↦ |M n ω|) μ := by
    simpa [Real.norm_eq_abs] using (hM.integrable n).norm
  have hX_abs_int : Integrable (fun ω ↦ |X n ω|) μ := by
    simpa [Real.norm_eq_abs] using (hX.integrable n).norm
  have hmartingale_event :
      ((c : ℝ) / 2) * μ.real EM ≤ μ[fun ω ↦ |M n ω|] := by
    -- Proof comment: apply the maximal event bound to the nonnegative submartingale `|M|`.
    have hbase :
        ((c : ℝ) / 2) * μ.real EM ≤ ∫ ω in EM, |M n ω| ∂μ := by
      simpa only [EM, absRunningMax_apply] using
        (submartingale_maximal_event_expectation_bounds
          (X := fun i ω ↦ |M i ω|) hM_abs n hhalf_pos).1
    exact hbase.trans <|
      integral_mono_measure μ.restrict_le_self (ae_of_all _ fun ω ↦ abs_nonneg (M n ω))
        hM_abs_int
  have hpredictable_event :
      ((c : ℝ) / 2) * μ.real EA ≤ μ[fun ω ↦ A n ω] := by
    -- Proof comment: Markov's inequality controls the predictable terminal contribution.
    simpa [EA, A] using
      (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ) hA_nonneg hA_int ((c : ℝ) / 2))
  have hsplit_ae : E ≤ᵐ[μ] Set.union EM EA := by
    -- Proof comment: if neither half-threshold event occurs, the pathwise decomposition bound
    -- contradicts membership in the full-threshold event.
    filter_upwards [absRunningMax_le_martingalePart_add_predictablePart hX n] with ω hω
    change absRunningMax X n ω ≤ absRunningMax M n ω + A n ω at hω
    intro hE
    by_cases hEM : (c : ℝ) / 2 ≤ absRunningMax M n ω
    · show ω ∈ Set.union EM EA
      exact Or.inl hEM
    · have hEM' : absRunningMax M n ω < (c : ℝ) / 2 := lt_of_not_ge hEM
      show ω ∈ Set.union EM EA
      right
      have hE' : (c : ℝ) ≤ absRunningMax X n ω := hE
      have hEA : (c : ℝ) / 2 ≤ A n ω := by
        linarith
      exact hEA
  have hmeasure_split : μ.real E ≤ μ.real EM + μ.real EA := by
    calc
      μ.real E ≤ μ.real (Set.union EM EA) := by
        exact ENNReal.toReal_mono (measure_ne_top μ (Set.union EM EA)) (measure_mono_ae hsplit_ae)
      _ ≤ μ.real EM + μ.real EA := MeasureTheory.measureReal_union_le EM EA
  have hscaled_split :
      (c : ℝ) * μ.real E ≤ (c : ℝ) * μ.real EM + (c : ℝ) * μ.real EA := by
    nlinarith
  have hmartingale_scaled : (c : ℝ) * μ.real EM ≤ 2 * μ[fun ω ↦ |M n ω|] := by
    linarith
  have hpredictable_scaled : (c : ℝ) * μ.real EA ≤ 2 * μ[fun ω ↦ A n ω] := by
    linarith
  have hM_pointwise : ∀ᵐ ω ∂μ, |M n ω| ≤ |X n ω| + A n ω := by
    -- Proof comment: rearrange the Doob decomposition and use the nonnegativity of `A_n`.
    filter_upwards [hA_nonneg] with ω hAω
    have hω : M n ω + A n ω = X n ω := by
      simpa [M, A, Pi.add_apply] using congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) n) ω
    have hsplit : M n ω = X n ω - A n ω := by linarith
    calc
      |M n ω| = |X n ω - A n ω| := by rw [hsplit]
      _ ≤ |X n ω| + |A n ω| := by
        simpa using (_root_.abs_sub_le (X n ω) 0 (A n ω))
      _ = |X n ω| + A n ω := by rw [abs_of_nonneg hAω]
  have hM_expectation :
      μ[fun ω ↦ |M n ω|] ≤ μ[fun ω ↦ |X n ω|] + μ[fun ω ↦ A n ω] := by
    -- Proof comment: integrate the pointwise comparison between `|M_n|` and `|X_n| + A_n`.
    calc
      μ[fun ω ↦ |M n ω|] ≤ μ[fun ω ↦ |X n ω| + A n ω] := by
        exact integral_mono_ae hM_abs_int (hX_abs_int.add hA_int) hM_pointwise
      _ = μ[fun ω ↦ |X n ω|] + μ[fun ω ↦ A n ω] := by
        simpa using integral_add hX_abs_int hA_int
  have hA_expectation :
      μ[fun ω ↦ A n ω] ≤ μ[fun ω ↦ |X 0 ω|] + μ[fun ω ↦ |X n ω|] := by
    exact hX.integral_predictablePart_le n
  calc
    (c : ℝ) * μ.real E ≤ 2 * μ[fun ω ↦ |M n ω|] + 2 * μ[fun ω ↦ A n ω] := by
      linarith
    _ ≤ 2 * (μ[fun ω ↦ |X n ω|] + μ[fun ω ↦ A n ω]) + 2 * μ[fun ω ↦ A n ω] := by
      gcongr
    _ = 2 * μ[fun ω ↦ |X n ω|] + 4 * μ[fun ω ↦ A n ω] := by ring
    _ ≤ 2 * μ[fun ω ↦ |X n ω|] +
          4 * (μ[fun ω ↦ |X 0 ω|] + μ[fun ω ↦ |X n ω|]) := by
      gcongr
    _ = 4 * μ[fun ω ↦ |X 0 ω|] + 6 * μ[fun ω ↦ |X n ω|] := by ring

-- Proof sketch: if `X` is a submartingale, combine Doob's decomposition with the maximal-event
-- estimate applied to the absolute martingale part and predictable monotonicity for the
-- finite-variation part.
-- If `X` is a supermartingale, apply the same argument to `-X`, noting that the running maxima of
-- `|-X|` and `|X|` agree pointwise and that `|(-X) n| = |X n|`.
/-- For a real submartingale or supermartingale under a finite measure and a positive threshold
`c`, the product of `c` and the measure of the absolute running-maximum event through time `n`
is bounded by `ENNReal.ofReal` applied to the real weighted sum of the endpoint absolute
integrals, with coefficients twelve at time zero and nine at time `n`. -/
public theorem submartingale_or_supermartingale_absRunningMax_tail_bound
    (hX : Submartingale X ℱ μ ∨ Supermartingale X ℱ μ) (n : ℕ) (c : NNReal) (hc : 0 < c) :
    c * μ {ω | (c : ℝ) ≤ absRunningMax X n ω} ≤
      ENNReal.ofReal (12 * μ[fun ω ↦ |X 0 ω|] + 9 * μ[fun ω ↦ |X n ω|]) := by
  let E : Set Ω := {ω | (c : ℝ) ≤ absRunningMax X n ω}
  have hX0_nonneg : 0 ≤ μ[fun ω ↦ |X 0 ω|] := by
    -- Proof comment: integrals of nonnegative functions are nonnegative.
    exact integral_nonneg fun ω ↦ abs_nonneg (X 0 ω)
  have hXn_nonneg : 0 ≤ μ[fun ω ↦ |X n ω|] := by
    -- Proof comment: the same positivity applies to the terminal absolute value.
    exact integral_nonneg fun ω ↦ abs_nonneg (X n ω)
  rcases hX with hsub | hsuper
  · -- Proof comment: use the stronger real-valued submartingale estimate and relax the constants.
    have hreal :
        (c : ℝ) * μ.real E ≤ 12 * μ[fun ω ↦ |X 0 ω|] + 9 * μ[fun ω ↦ |X n ω|] := by
      refine (hsub.absRunningMax_tail_bound_real n c hc).trans ?_
      linarith
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_measureReal (measure_ne_top μ E)] at h
    exact h
  · -- Apply the submartingale estimate to `-X` and simplify the absolute quantities.
    have hneg :
        (c : ℝ) * μ.real E ≤ 4 * μ[fun ω ↦ |X 0 ω|] + 6 * μ[fun ω ↦ |X n ω|] := by
      simpa only [E, absRunningMax_neg, Pi.neg_apply, abs_neg] using
        hsuper.neg.absRunningMax_tail_bound_real n c hc
    have hreal :
        (c : ℝ) * μ.real E ≤ 12 * μ[fun ω ↦ |X 0 ω|] + 9 * μ[fun ω ↦ |X n ω|] := by
      exact hneg.trans <| by linarith
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ofReal_measureReal (measure_ne_top μ E)] at h
    exact h

/-- if `X` is pointwise nonnegative, then the absolute running maximum
up to time `n` is the usual running maximum. -/
public lemma absRunningMax_eq_sup_of_nonneg (hnonneg : 0 ≤ X) (n : ℕ) (ω : Ω) :
    absRunningMax X n ω = (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k ω) := by
  -- Proof comment: every value in the finite supremum is nonnegative, so `abs` disappears termwise.
  simpa only [absRunningMax_apply] using
    (Finset.sup'_congr (s := range (n + 1)) (H := nonempty_range_add_one) rfl
      (fun k hk ↦ abs_of_nonneg (hnonneg k ω)))

/-- For a real martingale or a pointwise nonnegative submartingale on a finite measure space,
a positive threshold times the mass of the absolute running-maximum crossing event is bounded
by the lower integral of the terminal absolute value over that event. -/
public lemma mul_measure_le_setLIntegral_terminal_abs
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    {threshold : ℝ} (hthreshold : 0 < threshold) (n : ℕ) :
    ENNReal.ofReal threshold * μ {ω | threshold ≤ absRunningMax X n ω} ≤
      ∫⁻ ω in {ω | threshold ≤ absRunningMax X n ω}, ENNReal.ofReal |X n ω| ∂μ := by
  let A : Set Ω := {ω | threshold ≤ absRunningMax X n ω}
  have hA_nonneg : 0 ≤ᵐ[μ.restrict A] fun ω ↦ |X n ω| := by
    filter_upwards with ω
    exact abs_nonneg (X n ω)
  rcases hX with hmart | ⟨hsub, hnonneg⟩
  · have hsubAbs : Submartingale (fun i ω ↦ |X i ω|) ℱ μ := hmart.submartingale_abs
    have hboundReal :
        threshold * μ.real A ≤ ∫ ω in A, |X n ω| ∂μ := by
      exact (submartingale_maximal_event_expectation_bounds
        (X := fun i ω ↦ |X i ω|) hsubAbs n hthreshold).1
    have hlintegral :
        ENNReal.ofReal (∫ ω in A, |X n ω| ∂μ) =
          ∫⁻ ω in A, ENNReal.ofReal |X n ω| ∂μ := by
      -- Proof comment: on the restricted measure, the integrand is nonnegative, so the real set
      -- integral matches the `ENNReal` lower integral.
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := μ.restrict A) (hsubAbs.integrable n).integrableOn hA_nonneg]
    calc
      ENNReal.ofReal threshold * μ A = ENNReal.ofReal (threshold * μ.real A) := by
        rw [ENNReal.ofReal_mul hthreshold.le, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (∫ ω in A, |X n ω| ∂μ) := ENNReal.ofReal_le_ofReal hboundReal
      _ = ∫⁻ ω in A, ENNReal.ofReal |X n ω| ∂μ := hlintegral
  · have hA_eq :
        A = {ω | threshold ≤ (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω} := by
      ext ω
      change (threshold ≤ absRunningMax X n ω) ↔
        threshold ≤ (range (n + 1)).sup' nonempty_range_add_one (fun k ↦ X k ω)
      rw [absRunningMax_eq_sup_of_nonneg hnonneg]
    have hboundReal :
        threshold * μ.real A ≤ ∫ ω in A, |X n ω| ∂μ := by
      rw [hA_eq]
      exact (submartingale_maximal_event_expectation_bounds (X := X) hsub n hthreshold).1.trans
        (submartingale_maximal_event_expectation_bounds (X := X) hsub n hthreshold).2
    have habsIntegrable : Integrable (fun ω ↦ |X n ω|) (μ.restrict A) := by
      exact (hsub.integrable n).abs.restrict
    have hlintegral :
        ENNReal.ofReal (∫ ω in A, |X n ω| ∂μ) =
          ∫⁻ ω in A, ENNReal.ofReal |X n ω| ∂μ := by
      -- Proof comment: the terminal absolute value remains nonnegative on the restricted measure.
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (μ := μ.restrict A) habsIntegrable hA_nonneg]
    calc
      ENNReal.ofReal threshold * μ A = ENNReal.ofReal (threshold * μ.real A) := by
        rw [ENNReal.ofReal_mul hthreshold.le, ofReal_measureReal]
      _ ≤ ENNReal.ofReal (∫ ω in A, |X n ω| ∂μ) := ENNReal.ofReal_le_ofReal hboundReal
      _ = ∫⁻ ω in A, ENNReal.ofReal |X n ω| ∂μ := hlintegral

omit [IsFiniteMeasure μ] in
/-- under the martingale or positive-submartingale hypotheses, the
running absolute maximum up to time `n` is measurable. -/
private lemma measurable_absRunningMax_of_martingale_or_nonneg_submartingale
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) (n : ℕ) :
    Measurable fun ω ↦ absRunningMax X n ω := by
  -- Proof comment: each time slice is measurable, so the finite supremum of their absolute values
  -- is measurable as well.
  apply measurable_absRunningMax
  intro k _
  rcases hX with hmart | ⟨hsub, _⟩
  · exact (hmart.stronglyMeasurable k).measurable.le (ℱ.le k)
  · exact (hsub.stronglyMeasurable k).measurable.le (ℱ.le k)

/-- pointwise, the terminal `p`-th power is bounded by the running
maximal `p`-th power. -/
private lemma ofReal_terminal_abs_rpow_le_absRunningMax_rpow
    {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (|X n ω| ^ p) ≤
      ENNReal.ofReal (absRunningMax X n ω ^ p) := by
  -- Proof comment: the terminal absolute value is one term in the finite running maximum.
  have hle : |X n ω| ≤ absRunningMax X n ω := by
    exact abs_le_absRunningMax X ω le_rfl
  -- Proof comment: `x ↦ x^p` is monotone on `ℝ≥0` for `p ≥ 0`, and `ENNReal.ofReal` preserves
  -- the resulting order.
  have hrpow : |X n ω| ^ p ≤ absRunningMax X n ω ^ p := by
    exact Real.rpow_le_rpow (abs_nonneg _) hle hp
  exact ENNReal.ofReal_le_ofReal hrpow

/-- Doob's tail inequality for a real martingale or a pointwise nonnegative submartingale
on a finite measure space. For `p ≥ 1` and a positive threshold, the threshold to the power `p`
times the mass of the absolute running-maximum crossing event is bounded by the terminal
absolute `p`-th moment. -/
-- At exponent one use the restricted terminal integral bound directly. For larger exponents
-- apply Hölder's inequality to that integral and the crossing-event indicator.
public theorem doob_tail_bound
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) {p threshold : ℝ}
    (hp : 1 ≤ p) (hthreshold : 0 < threshold)
    (n : ℕ) :
    ENNReal.ofReal (Real.rpow threshold p) *
        μ {ω | threshold ≤ absRunningMax X n ω} ≤
      ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ := by
  let A : Set Ω := {ω | threshold ≤ absRunningMax X n ω}
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |X n ω|
  have hA_meas : MeasurableSet A := by
    exact measurableSet_le measurable_const (measurable_absRunningMax_of_martingale_or_nonneg_submartingale (X := X) hX n)
  have hXn_meas : Measurable fun ω ↦ X n ω := by
    rcases hX with hmart | ⟨hsub, _⟩
    · exact (hmart.stronglyMeasurable n).measurable.le (ℱ.le n)
    · exact (hsub.stronglyMeasurable n).measurable.le (ℱ.le n)
  have hf_meas : AEMeasurable f μ := by
    exact (hXn_meas.abs.ennreal_ofReal).aemeasurable
  rcases eq_or_lt_of_le hp with rfl | hp1
  · -- Proof comment: the endpoint `p = 1` is exactly the exponent-`1` maximal-event estimate.
    have hbound :=
      (mul_measure_le_setLIntegral_terminal_abs (X := X) hX hthreshold n).trans
        (MeasureTheory.setLIntegral_le_lintegral A f)
    simpa [A, f, Real.rpow_one] using hbound
  · let q : ℝ := p / (p - 1)
    have hp0 : 0 ≤ p := le_of_lt (lt_of_lt_of_le zero_lt_one hp)
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    let g : Ω → ℝ≥0∞ := Set.indicator A (fun _ ↦ (1 : ℝ≥0∞))
    have hg_meas : AEMeasurable g μ := by
      exact (measurable_const.indicator hA_meas).aemeasurable
    have hset_eq : ∫⁻ ω in A, f ω ∂μ = ∫⁻ ω, (f * g) ω ∂μ := by
      have hfg : (fun ω ↦ f ω * g ω) = Set.indicator A f := by
        funext ω
        by_cases hω : ω ∈ A
        · simp [f, g, hω]
        · simp [f, g, hω]
      rw [show (fun ω ↦ (f * g) ω) = (fun ω ↦ f ω * g ω) by rfl]
      rw [hfg, MeasureTheory.lintegral_indicator hA_meas]
    have hgpow_eq : (fun ω ↦ g ω ^ q) = g := by
      funext ω
      by_cases hω : ω ∈ A
      · simp [g, hω]
      · simp [g, hω, hpq.symm.pos]
    have hfpow_eq :
        (fun ω ↦ f ω ^ p) = fun ω ↦ ENNReal.ofReal (|X n ω| ^ p) := by
      funext ω
      simp [f, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (X n ω)) hp0]
    have hholder :
        ∫⁻ ω in A, f ω ∂μ ≤
          (∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ^ (1 / p) *
            (μ A) ^ (1 / q) := by
      have hbase := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf_meas hg_meas
      rw [← hset_eq] at hbase
      rw [hfpow_eq, hgpow_eq] at hbase
      have hg_int : ∫⁻ ω, g ω ∂μ = μ A := by
        exact MeasureTheory.lintegral_indicator_fun_one hA_meas
      rw [hg_int] at hbase
      exact hbase
    have hbridge :
        ENNReal.ofReal threshold * μ A ≤
          (∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ^ (1 / p) *
            (μ A) ^ (1 / q) := by
      exact (mul_measure_le_setLIntegral_terminal_abs (X := X) hX hthreshold n).trans hholder
    by_cases hA_zero : μ A = 0
    · change ENNReal.ofReal (Real.rpow threshold p) * μ A ≤
        ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ
      simp [hA_zero]
    · have hA_top : μ A ≠ ∞ := measure_ne_top μ A
      have hA_factor : μ A = (μ A) ^ (1 / p) * (μ A) ^ (1 / q) := by
        rw [← ENNReal.rpow_add _ _ hA_zero hA_top]
        rw [show 1 / p + 1 / q = 1 by simpa [one_div] using hpq.inv_add_inv_eq_one]
        rw [ENNReal.rpow_one]
      have hAq_pos : 0 < (μ A) ^ (1 / q) := by
        exact ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr hA_zero) hA_top
      have hAq_top : (μ A) ^ (1 / q) ≠ ∞ := by
        exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt (one_div_pos.mpr hpq.symm.pos)) hA_top
      have hcancel :
          ENNReal.ofReal threshold * (μ A) ^ (1 / p) ≤
            (∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ^ (1 / p) := by
        have hbridge' :
            (ENNReal.ofReal threshold * (μ A) ^ (1 / p)) * (μ A) ^ (1 / q) ≤
              (∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ^ (1 / p) *
                (μ A) ^ (1 / q) := by
          calc
            (ENNReal.ofReal threshold * (μ A) ^ (1 / p)) * (μ A) ^ (1 / q)
                = ENNReal.ofReal threshold * μ A := by
                    rw [mul_assoc, ← hA_factor]
            _ ≤ (∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ^ (1 / p) *
                  (μ A) ^ (1 / q) := hbridge
        exact (ENNReal.mul_le_mul_iff_left hAq_pos.ne' hAq_top).1 hbridge'
      have hpow := ENNReal.rpow_le_rpow hcancel hp0
      calc
        ENNReal.ofReal (Real.rpow threshold p) * μ A
            = (ENNReal.ofReal threshold * (μ A) ^ (1 / p)) ^ p := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
                rw [ENNReal.ofReal_rpow_of_nonneg hthreshold.le hp0]
                congr 1
                rw [← ENNReal.rpow_mul]
                have hpp : (1 / p) * p = 1 := by
                  field_simp [hp1.ne']
                rw [hpp, ENNReal.rpow_one]
        _ ≤ ((∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ) ^ (1 / p)) ^ p := hpow
        _ = ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ := by
            rw [← ENNReal.rpow_mul]
            have hpp : (1 / p) * p = 1 := by
              field_simp [hp1.ne']
            rw [hpp, ENNReal.rpow_one]

omit [IsFiniteMeasure μ] in
/-- For a nonnegative real exponent `p`, the terminal absolute `p`-th moment of a real process
is at most the `p`-th moment of its absolute running maximum. -/
-- Proof sketch: for every `ω`, the terminal absolute value `|X n ω|` is one of the terms entering
-- the maximum `|X|*_n ω`, so pointwise monotonicity of `x ↦ x^p` on `ℝ≥0` for `p ≥ 0` and
-- monotonicity of the lower integral give the estimate.
public theorem lintegral_terminal_abs_rpow_le_absRunningMax_rpow
    {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (absRunningMax X n ω ^ p) ∂μ := by
  -- Proof comment: integrate the pointwise comparison between the terminal value and the running
  -- maximum.
  refine MeasureTheory.lintegral_mono fun ω ↦ ?_
  exact ofReal_terminal_abs_rpow_le_absRunningMax_rpow (X := X) hp n ω

/-- the level set of the natural cutoff `min (|X|*_n) N` reduces to the
running-max event when `t ≤ N` and is empty otherwise. -/
private lemma absRunningMax_cutoff_event {t : ℝ} (n N : ℕ) :
    {ω | t ≤ min (absRunningMax X n ω) (N : ℝ)} =
      if t ≤ (N : ℝ) then {ω | t ≤ absRunningMax X n ω} else ∅ := by
  -- Proof comment: `t ≤ min a N` is equivalent to `t ≤ a` together with the deterministic scalar
  -- condition `t ≤ N`.
  ext x
  by_cases ht : t ≤ (N : ℝ)
  · simp [ht]
  · simp [ht]

omit [IsFiniteMeasure μ] in
/-- the full running-max `p`-moment is the supremum of the moments of the
natural cutoffs `min (|X|*_n) N`. -/
private lemma lintegral_absRunningMax_rpow_eq_iSup_cutoff
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (absRunningMax X n ω ^ p) ∂μ =
      ⨆ N : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ := by
  let f : ℕ → Ω → ℝ≥0∞ := fun N ω ↦
    ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p)
  have hmeasAbsMax : Measurable fun ω ↦ absRunningMax X n ω :=
    measurable_absRunningMax_of_martingale_or_nonneg_submartingale (X := X) hX n
  have hmeas : ∀ N, Measurable (f N) := by
    intro N
    -- Proof comment: each cutoff is a measurable real function, and `ENNReal.ofReal` preserves
    -- measurability.
    have hcut : Measurable fun ω ↦ min (absRunningMax X n ω) (N : ℝ) :=
      hmeasAbsMax.min measurable_const
    exact ((Real.continuous_rpow_const hp.le).measurable.comp hcut).ennreal_ofReal
  have hmono : Monotone f := by
    intro N M hNM ω
    -- Proof comment: the cutoff increases with `N`, so monotonicity of `x ↦ x^p` on `ℝ≥0`
    -- gives monotonicity of the ENNReal integrand family.
    have habs_nonneg : 0 ≤ absRunningMax X n ω := by
      have hle : |X n ω| ≤ absRunningMax X n ω := by
        exact abs_le_absRunningMax X ω le_rfl
      exact le_trans (abs_nonneg _) hle
    have hmin_le :
        min (absRunningMax X n ω) (N : ℝ) ≤ min (absRunningMax X n ω) (M : ℝ) := by
      exact min_le_min le_rfl (by exact_mod_cast hNM)
    exact ENNReal.ofReal_le_ofReal <|
      Real.rpow_le_rpow (le_min habs_nonneg (Nat.cast_nonneg N)) hmin_le hp.le
  have hpointwise :
      (fun ω ↦ ENNReal.ofReal (absRunningMax X n ω ^ p)) = fun ω ↦ ⨆ N : ℕ, f N ω := by
    funext ω
    apply le_antisymm
    · -- Proof comment: once the natural cutoff exceeds the running maximum, the cutoff integrand
      -- becomes exactly the full integrand.
      obtain ⟨N, hN⟩ := exists_nat_gt (absRunningMax X n ω)
      have hmin : min (absRunningMax X n ω) (N : ℝ) = absRunningMax X n ω := by
        exact min_eq_left (le_of_lt hN)
      exact le_iSup_of_le N (by simp [f, hmin])
    · -- Proof comment: every cutoff integrand is pointwise bounded by the full running-max
      -- integrand.
      refine iSup_le fun N ↦ ?_
      have habs_nonneg : 0 ≤ absRunningMax X n ω := by
        have hle : |X n ω| ≤ absRunningMax X n ω := by
          exact abs_le_absRunningMax X ω le_rfl
        exact le_trans (abs_nonneg _) hle
      exact ENNReal.ofReal_le_ofReal <|
        Real.rpow_le_rpow (le_min habs_nonneg (Nat.cast_nonneg N))
          (min_le_left _ _) hp.le
  -- Proof comment: monotone convergence turns the pointwise supremum of the cutoff family into
  -- the supremum of their lower integrals.
  rw [hpointwise, MeasureTheory.lintegral_iSup hmeas hmono]

/-- the `p`-moment of a natural cutoff of `|X|*_n` is controlled by the
corresponding weighted `(p - 1)`-moment. -/
private lemma lintegral_absRunningMax_cutoff_rpow_le_weighted
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) {p : ℝ} (hp : 1 < p) (n N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        ∫⁻ ω, ENNReal.ofReal |X n ω| *
          ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) (p - 1)) ∂μ := by
  let cutoff : Ω → ℝ := fun ω ↦ min (absRunningMax X n ω) (N : ℝ)
  let weight : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |X n ω|
  let ν : Measure Ω := μ.withDensity weight
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp0_le : 0 ≤ p := le_of_lt hp0
  have hp_sub : 0 < p - 1 := sub_pos.2 hp
  have habs_nonneg : ∀ ω, 0 ≤ absRunningMax X n ω := by
    intro ω
    have hle : |X n ω| ≤ absRunningMax X n ω := by
      exact abs_le_absRunningMax X ω le_rfl
    exact le_trans (abs_nonneg _) hle
  have hcut_nonneg : 0 ≤ᵐ[μ] cutoff := by
    filter_upwards with ω
    exact le_min (habs_nonneg ω) (Nat.cast_nonneg N)
  have hcut_nonneg_ν : 0 ≤ᵐ[ν] cutoff := by
    filter_upwards with ω
    exact le_min (habs_nonneg ω) (Nat.cast_nonneg N)
  have hcut_meas : Measurable cutoff := by
    exact (measurable_absRunningMax_of_martingale_or_nonneg_submartingale (X := X) hX n).min measurable_const
  have hXn_meas : Measurable fun ω ↦ X n ω := by
    rcases hX with hmart | ⟨hsub, _⟩
    · exact (hmart.stronglyMeasurable n).measurable.le (ℱ.le n)
    · exact (hsub.stronglyMeasurable n).measurable.le (ℱ.le n)
  have hweight_meas : Measurable weight := by
    exact hXn_meas.abs.ennreal_ofReal
  have hcutpow_meas :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.rpow (cutoff ω) (p - 1))) μ := by
    exact
      (Measurable.ennreal_ofReal
        ((Real.continuous_rpow_const (sub_nonneg.2 hp.le)).measurable.comp hcut_meas)).aemeasurable
  have hleft_layer :
      ∫⁻ ω, ENNReal.ofReal (Real.rpow (cutoff ω) p) ∂μ =
        ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi 0, μ {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 1)) := by
    simpa [cutoff] using
      (MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul
        (μ := μ) hcut_nonneg hcut_meas.aemeasurable hp0)
  have hweighted_eq :
      ∫⁻ ω, ENNReal.ofReal (Real.rpow (cutoff ω) (p - 1)) ∂ν =
        ∫⁻ ω, weight ω * ENNReal.ofReal (Real.rpow (cutoff ω) (p - 1)) ∂μ := by
    exact
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
        hweight_meas.aemeasurable hcutpow_meas
  have hright_layer_raw :=
    MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul (μ := ν)
      hcut_nonneg_ν hcut_meas.aemeasurable hp_sub
  have hright_layer :
      ∫⁻ ω, ENNReal.ofReal (Real.rpow (cutoff ω) (p - 1)) ∂ν =
        ENNReal.ofReal (p - 1) *
          ∫⁻ t in Set.Ioi 0, ν {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 2)) := by
    have hexponent : p - 1 - 1 = p - 2 := by ring
    rw [hexponent] at hright_layer_raw
    exact hright_layer_raw
  have htail_compare :
      ∫⁻ t in Set.Ioi 0, μ {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ t in Set.Ioi 0, ν {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 2)) := by
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    let At : Set Ω := {ω | t ≤ cutoff ω}
    have hAt_meas : MeasurableSet At := measurableSet_le measurable_const hcut_meas
    have hν_apply : ν At = ∫⁻ ω in At, weight ω ∂μ := by
      simpa [ν] using (withDensity_apply (μ := μ) (f := weight) (s := At) hAt_meas)
    have hbridge_t : ENNReal.ofReal t * μ At ≤ ν At := by
      have hAt := absRunningMax_cutoff_event (X := X) (t := t) n N
      by_cases htN : t ≤ (N : ℝ)
      · have hAt_eq : At = {ω | t ≤ absRunningMax X n ω} := by
          simpa only [ite_eq_left htN] using hAt
        calc
          ENNReal.ofReal t * μ At = ENNReal.ofReal t * μ {ω | t ≤ absRunningMax X n ω} := by
            rw [hAt_eq]
          _ ≤ ∫⁻ ω in {ω | t ≤ absRunningMax X n ω}, weight ω ∂μ := by
            simpa [weight] using (mul_measure_le_setLIntegral_terminal_abs (X := X) hX ht0 n)
          _ = ∫⁻ ω in At, weight ω ∂μ := by rw [hAt_eq]
          _ = ν At := hν_apply.symm
      · have hAt_empty : At = ∅ := by
          simpa only [ite_eq_right htN] using hAt
        simp [hAt_empty, ν]
    have ht_split :
        ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal t * ENNReal.ofReal (t ^ (p - 2)) := by
      have hreal :
          t ^ (p - 1) = t * (t ^ (p - 2)) := by
        calc
          t ^ (p - 1) = t ^ (1 + (p - 2)) := by ring_nf
          _ = t ^ (1 : ℝ) * t ^ (p - 2) := by
              exact Real.rpow_add ht0 (1 : ℝ) (p - 2)
          _ = t * Real.rpow t (p - 2) := by simp
      rw [hreal, ENNReal.ofReal_mul ht0.le]
    calc
      μ At * ENNReal.ofReal (t ^ (p - 1))
          = (ENNReal.ofReal t * μ At) * ENNReal.ofReal (t ^ (p - 2)) := by
              rw [ht_split, mul_assoc, mul_left_comm]
      _ ≤ ν At * ENNReal.ofReal (t ^ (p - 2)) := by
        exact mul_le_mul_left hbridge_t _
  have hconst :
      ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp0_le (sub_nonneg.2 hp.le))]
    field_simp [hp.ne']
  calc
    ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ
        = ENNReal.ofReal p *
            ∫⁻ t in Set.Ioi 0, μ {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 1)) := by
              simpa [cutoff] using hleft_layer
    _ ≤ ENNReal.ofReal p *
          ∫⁻ t in Set.Ioi 0, ν {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 2)) := by
            exact mul_le_mul_right htail_compare _
    _ = ENNReal.ofReal (p / (p - 1)) *
          ∫⁻ ω, weight ω * ENNReal.ofReal (Real.rpow (cutoff ω) (p - 1)) ∂μ := by
            calc
              ENNReal.ofReal p *
                  ∫⁻ t in Set.Ioi 0, ν {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 2))
                  = ENNReal.ofReal (p / (p - 1)) *
                      (ENNReal.ofReal (p - 1) *
                        ∫⁻ t in Set.Ioi 0,
                          ν {ω | t ≤ cutoff ω} * ENNReal.ofReal (t ^ (p - 2))) := by
                          rw [← hconst, mul_assoc]
              _ = ENNReal.ofReal (p / (p - 1)) *
                    ∫⁻ ω, weight ω * ENNReal.ofReal (Real.rpow (cutoff ω) (p - 1)) ∂μ := by
                      rw [← hright_layer, hweighted_eq]
    _ =
        ENNReal.ofReal (p / (p - 1)) *
          ∫⁻ ω, ENNReal.ofReal |X n ω| *
            ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) (p - 1)) ∂μ := by
              simp [cutoff, weight]

/-- Applying `ENNReal.ofReal` commutes with taking a nonnegative real power of the
absolute running maximum truncated at a natural cutoff. -/
private lemma ofReal_absRunningMax_cutoff_rpow (n N : ℕ) {r : ℝ} (hr : 0 ≤ r) (ω : Ω) :
    (ENNReal.ofReal (min (absRunningMax X n ω) (N : ℝ))) ^ r =
      ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) r) := by
  -- Proof comment: the natural cutoff is pointwise nonnegative, so `ENNReal.ofReal_rpow_of_nonneg`
  -- identifies the two spellings of the same power.
  have hcut_nonneg : 0 ≤ min (absRunningMax X n ω) (N : ℝ) := by
    have hmax_nonneg : 0 ≤ absRunningMax X n ω := by
      have hle : |X n ω| ≤ absRunningMax X n ω := by
        exact abs_le_absRunningMax X ω le_rfl
      exact le_trans (abs_nonneg _) hle
    exact le_min hmax_nonneg (Nat.cast_nonneg N)
  simpa using ENNReal.ofReal_rpow_of_nonneg hcut_nonneg hr

/-- Under a finite measure, the moment of the absolute running maximum truncated at a
natural cutoff is finite for every nonnegative real exponent. -/
private lemma lintegral_absRunningMax_cutoff_rpow_ne_top {p : ℝ} (hp : 0 ≤ p) (n N : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ) ≠ ∞ := by
  -- Proof comment: compare the cutoff integrand with the constant bound `N^p` and use finiteness
  -- of the ambient measure.
  have hbound :
      ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ ≤
        ENNReal.ofReal ((N : ℝ) ^ p) * μ Set.univ := by
    calc
      ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal ((N : ℝ) ^ p) ∂μ := by
            refine MeasureTheory.lintegral_mono fun ω ↦ ?_
            have hcut_nonneg : 0 ≤ min (absRunningMax X n ω) (N : ℝ) := by
              have hmax_nonneg : 0 ≤ absRunningMax X n ω := by
                have hle : |X n ω| ≤ absRunningMax X n ω := by
                  exact abs_le_absRunningMax X ω le_rfl
                exact le_trans (abs_nonneg _) hle
              exact le_min hmax_nonneg (Nat.cast_nonneg N)
            exact ENNReal.ofReal_le_ofReal <|
              Real.rpow_le_rpow hcut_nonneg (min_le_right _ _) hp
      _ = ENNReal.ofReal ((N : ℝ) ^ p) * μ Set.univ := by
            simp [MeasureTheory.lintegral_const]
  have hconst_ne_top : ENNReal.ofReal ((N : ℝ) ^ p) * μ Set.univ ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ Set.univ)
  -- Proof comment: if the cutoff moment were infinite, the finite constant upper bound would also
  -- have to be infinite.
  intro htop
  have hbound' := hbound
  rw [htop] at hbound'
  exact hconst_ne_top (top_le_iff.mp hbound')

/-- once Hölder gives `I ≤ C * A^(1/p) * I^(1/q)`, the finite nonzero
factor `I^(1/q)` can be cancelled to recover the sharp constant `C^p`. -/
private lemma le_rpow_mul_of_holder_bound {I A C : ℝ≥0∞} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hI0 : I ≠ 0) (hItop : I ≠ ∞)
    (h : I ≤ C * A ^ (1 / p) * I ^ (1 / q)) :
    I ≤ C ^ p * A := by
  have hp0 : 0 ≤ p := hpq.nonneg
  have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
    -- Proof comment: the Hölder-conjugacy identity `1 / p + 1 / q = 1` splits the moment `I`
    -- into the cancellable factors needed for the standard Doob constant argument.
    rw [← ENNReal.rpow_add _ _ hI0 hItop]
    rw [show 1 / p + 1 / q = 1 by simpa [one_div] using hpq.inv_add_inv_eq_one]
    rw [ENNReal.rpow_one]
  have hIq_pos : 0 < I ^ (1 / q) := by
    exact ENNReal.rpow_pos (bot_lt_iff_ne_bot.mpr hI0) hItop
  have hIq_ne_top : I ^ (1 / q) ≠ ∞ := by
    exact ENNReal.rpow_ne_top_of_nonneg (le_of_lt (one_div_pos.mpr hpq.symm.pos)) hItop
  have hcancel : I ^ (1 / p) ≤ C * A ^ (1 / p) := by
    -- Proof comment: rewrite `I` as the product of its two conjugate powers and cancel the
    -- positive finite factor `I^(1/q)` on the right.
    have h' : I ^ (1 / p) * I ^ (1 / q) ≤ (C * A ^ (1 / p)) * I ^ (1 / q) := by
      calc
        I ^ (1 / p) * I ^ (1 / q) = I := hsplit.symm
        _ ≤ C * A ^ (1 / p) * I ^ (1 / q) := h
        _ = (C * A ^ (1 / p)) * I ^ (1 / q) := by rw [mul_assoc]
    exact (ENNReal.mul_le_mul_iff_left hIq_pos.ne' hIq_ne_top).1 h'
  have hpow := ENNReal.rpow_le_rpow hcancel hp0
  -- Proof comment: raising the cancelled inequality back to the `p`-th power recovers the sharp
  -- constant and removes the remaining fractional exponents.
  calc
    I = (I ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul]
          have hpp : (1 / p) * p = 1 := by
            field_simp [hpq.ne_zero]
          rw [hpp, ENNReal.rpow_one]
    _ ≤ (C * A ^ (1 / p)) ^ p := hpow
    _ = C ^ p * A := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
          congr 1
          rw [← ENNReal.rpow_mul]
          have hpp : (1 / p) * p = 1 := by
            field_simp [hpq.ne_zero]
          rw [hpp, ENNReal.rpow_one]

/-- each natural cutoff of the running maximum already satisfies the
Doob `L^p` bound with the sharp constant. -/
private lemma lintegral_absRunningMax_cutoff_rpow_le_doob
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) {p : ℝ} (hp : 1 < p) (n N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ ≤
      ENNReal.ofReal (Real.rpow (p / (p - 1)) p) *
        ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ := by
  -- Apply Hölder to the ENNReal cutoff and cancel the finite factor `I^(1/q)`.
  let q : ℝ := p / (p - 1)
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal |X n ω|
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (min (absRunningMax X n ω) (N : ℝ))
  let I : ℝ≥0∞ := ∫⁻ ω, g ω ^ p ∂μ
  let A : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ
  let C : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp0_le : 0 ≤ p := le_of_lt hp0
  have hpq : p.HolderConjugate q := by
    simpa only [q, Real.conjExponent] using Real.HolderConjugate.conjExponent hp
  have hXn_meas : Measurable fun ω ↦ X n ω := by
    rcases hX with hmart | ⟨hsub, _⟩
    · exact (hmart.stronglyMeasurable n).measurable.le (ℱ.le n)
    · exact (hsub.stronglyMeasurable n).measurable.le (ℱ.le n)
  have hf_meas : AEMeasurable f μ := by
    exact (hXn_meas.abs.ennreal_ofReal).aemeasurable
  have hg_meas : AEMeasurable g μ := by
    have hcut_meas : Measurable fun ω ↦ min (absRunningMax X n ω) (N : ℝ) := by
      exact (measurable_absRunningMax_of_martingale_or_nonneg_submartingale (X := X) hX n).min measurable_const
    exact hcut_meas.ennreal_ofReal.aemeasurable
  have hfpow :
      (fun ω ↦ f ω ^ p) = fun ω ↦ ENNReal.ofReal (|X n ω| ^ p) := by
    -- Proof comment: the `p`-power of the ENNReal terminal value is the same as the original
    -- real-valued `p`-moment integrand.
    funext ω
    simp [f, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (X n ω)) hp0_le]
  have hgpow :
      (fun ω ↦ g ω ^ p) =
        fun ω ↦ ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) := by
    -- Proof comment: rewrite the cutoff moment into the ENNReal spelling used by Hölder.
    funext ω
    simpa [g] using ofReal_absRunningMax_cutoff_rpow (X := X) n N hp0_le ω
  have hgsub :
      (fun ω ↦ g ω ^ (p - 1)) =
        fun ω ↦ ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) (p - 1)) := by
    -- Proof comment: the same normalization is needed for the weighted `(p - 1)`-moment on the
    -- right-hand side of the cutoff estimate.
    funext ω
    simpa [g] using
      ofReal_absRunningMax_cutoff_rpow (X := X) n N (sub_nonneg.2 hp.le) ω
  have hweighted_rhs :
      ∫⁻ ω, f ω * g ω ^ (p - 1) ∂μ =
        ∫⁻ ω, ENNReal.ofReal |X n ω| *
          ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) (p - 1)) ∂μ := by
    -- Proof comment: rewrite the weighted cutoff integrand into the real-power form of
    -- the previously proved weighted inequality.
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards with ω
    simp [f, congrFun hgsub ω]
  have hI_eq :
      I = ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ := by
    -- Proof comment: the cutoff moment `I` is just the same integral written through `g^p`.
    simp [I, hgpow]
  have hweighted :
      I ≤ C * ∫⁻ ω, f ω * g ω ^ (p - 1) ∂μ := by
    -- Proof comment: this is exactly the previously proved weighted cutoff inequality, rewritten
    -- into the ENNReal Hölder normal form.
    calc
      I = ∫⁻ ω, ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) p) ∂μ := hI_eq
      _ ≤ ENNReal.ofReal (p / (p - 1)) *
            ∫⁻ ω, ENNReal.ofReal |X n ω| *
              ENNReal.ofReal (Real.rpow (min (absRunningMax X n ω) (N : ℝ)) (p - 1)) ∂μ := by
            exact lintegral_absRunningMax_cutoff_rpow_le_weighted (X := X) hX hp n N
      _ = C * ∫⁻ ω, f ω * g ω ^ (p - 1) ∂μ := by
            simpa [C] using
              congrArg (fun z ↦ ENNReal.ofReal (p / (p - 1)) * z) hweighted_rhs.symm
  have hholder :
      ∫⁻ ω, f ω * g ω ^ (p - 1) ∂μ ≤ A ^ (1 / p) * I ^ (1 / q) := by
    -- Proof comment: apply the ENNReal Hölder inequality once the two power integrals are written
    -- in the stable `f^p` and `g^p` forms.
    simpa [A, I, hfpow, hgpow] using
      (ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hpq hf_meas hg_meas)
  have hmain : I ≤ C * A ^ (1 / p) * I ^ (1 / q) := by
    -- Proof comment: compose the weighted cutoff estimate with Hölder and reassociate the product
    -- so the cancellation helper applies verbatim.
    calc
      I ≤ C * ∫⁻ ω, f ω * g ω ^ (p - 1) ∂μ := hweighted
      _ ≤ C * (A ^ (1 / p) * I ^ (1 / q)) := by
            exact mul_le_mul_right hholder C
      _ = C * A ^ (1 / p) * I ^ (1 / q) := by rw [mul_assoc]
  have hItop : I ≠ ∞ := by
    simpa [I, hgpow] using lintegral_absRunningMax_cutoff_rpow_ne_top (X := X) hp0_le n N
  by_cases hI0 : I = 0
  · -- Proof comment: if the cutoff moment vanishes, the target inequality is immediate.
    rw [← hI_eq, hI0]
    exact bot_le
  · have hcancel : I ≤ C ^ p * A := le_rpow_mul_of_holder_bound hpq hI0 hItop hmain
    have hCp :
        C ^ p = ENNReal.ofReal (Real.rpow (p / (p - 1)) p) := by
      -- Proof comment: the cancellation helper returns the sharp constant as `C^p`; this final
      -- rewrite returns to the real-power spelling.
      simp [C, ENNReal.ofReal_rpow_of_nonneg
        (div_nonneg hp0_le (sub_nonneg.2 hp.le)) hp0_le]
    simpa [I, A, hgpow, hCp] using hcancel

/-- For a real martingale or a pointwise nonnegative submartingale on a finite measure space
and `p > 1`, the absolute running maximum's `p`-th moment is at most the classical Doob
constant `(p / (p - 1))^p` times the terminal absolute `p`-th moment. -/
-- Integrate the restricted terminal bound against the layer-cake weight for each cutoff,
-- apply Hölder's inequality, and pass to the limit by monotone convergence.
public theorem lintegral_absRunningMax_rpow_le_doob
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (absRunningMax X n ω ^ p) ∂μ ≤
      ENNReal.ofReal (Real.rpow (p / (p - 1)) p) *
        ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [lintegral_absRunningMax_rpow_eq_iSup_cutoff (X := X) hX hp0 n]
  -- Proof comment: each cutoff satisfies the same uniform Doob bound, so the supremum does too.
  refine iSup_le fun N ↦ ?_
  exact lintegral_absRunningMax_cutoff_rpow_le_doob (X := X) hX hp n N

end

end MeasureTheory
