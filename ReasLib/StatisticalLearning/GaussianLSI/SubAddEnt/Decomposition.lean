/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.GaussianLSI.SubAddEnt.Basic

/-!
# Entropy Decomposition (Chain Rule)

On a finite product of probability spaces, entropy splits into expected coordinate entropy
and the entropy of the coordinate average: Ent(f) = E[Ent^{(i)}(f)] + Ent(E^{(i)}[f]).

## Main Definitions

* `integralCondExpMulLog`: The integral ∫ E^{(i)}[f] · log(E^{(i)}[f]) dμ.

## Main Results

* `entropy_decomposition`: Entropy chain rule decomposition.
* `entropy_telescoping_pointwise`: Pointwise telescoping identity for entropy.
-/

open MeasureTheory ProbabilityTheory Real Set Filter

open scoped ENNReal NNReal BigOperators

noncomputable section

namespace SubAddEnt

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]

/-! ## Key Identities -/

/-- The integral ∫ E^{(i)}[f] · log(E^{(i)}[f]) dμ. -/
def integralCondExpMulLog (i : Fin n) (f : (Fin n → Ω) → ℝ) : ℝ :=
  ∫ x, condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ∂(Measure.pi μs)

/-!
## Entropy Decomposition
-/

/-- ∫ Ent^{(i)}(f) dμ = ∫ f log f dμ - ∫ E^{(i)}[f] · log(E^{(i)}[f]) dμ
when both logarithmic products are integrable. -/
theorem integral_condEntExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs))
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) (Measure.pi μs)) :
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) =
    ∫ x, f x * log (f x) ∂(Measure.pi μs) - integralCondExpMulLog (μs := μs) i f := by
  unfold condEntExceptCoord integralCondExpMulLog
  rw [integral_sub]
  · -- Apply tower property to the first integral
    rw [integral_condExpExceptCoord_mul_log i f hf_log_int]
  · -- E^{(i)}[f log f] is integrable
    exact condExpExceptCoord_integrable i (fun z => f z * log (f z)) hf_log_int
  · -- E^{(i)}[f] * log(E^{(i)}[f]) is integrable
    exact hEf_log_int

/-- For integrable `f`, Ent(E^{(i)}[f]) =
∫ E^{(i)}[f] · log(E^{(i)}[f]) dμ - (∫ f dμ) · log(∫ f dμ). -/
theorem entropy_condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f (Measure.pi μs)) :
    LogSobolev.entropy (Measure.pi μs) (condExpExceptCoord (μs := μs) i f) =
    integralCondExpMulLog (μs := μs) i f - (∫ x, f x ∂(Measure.pi μs)) * log (∫ x, f x ∂(Measure.pi μs)) := by
  unfold LogSobolev.entropy integralCondExpMulLog
  -- Use tower property: ∫ E^{(i)}[f] d(Measure.pi μs) = ∫ f d(Measure.pi μs)
  rw [condExpExceptCoord_expectation i f hf_int]

/-- Ent(f) = E[Ent^{(i)}(f)] + Ent(E^{(i)}[f]) when `f` and the logarithmic
products of `f` and its coordinate average are integrable. -/
theorem entropy_decomposition (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs))
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) (Measure.pi μs)) :
    LogSobolev.entropy (Measure.pi μs) f =
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) +
    LogSobolev.entropy (Measure.pi μs) (condExpExceptCoord (μs := μs) i f) := by
  -- LHS = ∫ f log f - (∫ f) * log(∫ f)
  -- RHS = (∫ f log f - ∫ E[f] log E[f]) + (∫ E[f] log E[f] - (∫ f) * log(∫ f))
  -- These are equal by cancellation
  rw [integral_condEntExceptCoord i f hf_log_int hEf_log_int]
  rw [entropy_condExpExceptCoord i f hf_int]
  unfold LogSobolev.entropy
  ring

/-!
## Corollaries
-/

/-- E[Ent^{(i)}(f)] = Ent(f) - Ent(E^{(i)}[f]) when `f` and the logarithmic
products of `f` and its coordinate average are integrable. -/
theorem integral_condEntExceptCoord_eq_entropy_sub (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs))
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) (Measure.pi μs)) :
    ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) =
    LogSobolev.entropy (Measure.pi μs) f -
    LogSobolev.entropy (Measure.pi μs) (condExpExceptCoord (μs := μs) i f) := by
  have h := entropy_decomposition i f hf_int hf_log_int hEf_log_int
  linarith

/-- Expected conditional entropy is nonnegative when `f` is almost everywhere
nonnegative and both `f` and `f log f` are integrable. -/
theorem integral_condEntExceptCoord_nonneg (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn : 0 ≤ᵐ[(Measure.pi μs)] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    0 ≤ ∫ x, condEntExceptCoord (μs := μs) i f x ∂(Measure.pi μs) := by
  -- Get the slice hypotheses as a.e. statements
  have hnn_ae := ae_nonneg_slice_of_ae_nonneg i f hf_nn
  have hint_ae := integrable_update_slice i f hf_int
  have hlogint_ae := integrable_update_slice i (fun z => f z * log (f z)) hf_log_int
  -- Use integral_nonneg_of_ae with the a.e. bound from Jensen
  apply integral_nonneg_of_ae
  filter_upwards [hnn_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
  exact condEntExceptCoord_nonneg_at i f x hnn hint hlogint

/-! ## Telescoping Entropy Decomposition -/

/-- **Pointwise Telescoping**: f·(log f - log(∫f)) = Σᵢ f·(log E_{i+1}[f] - log Eᵢ[f]). -/
theorem entropy_telescoping_pointwise (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    f x * (log (f x) - log (∫ z, f z ∂(Measure.pi μs))) =
    ∑ i : Fin n, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                        log (condExpFirstK (μs := μs) i.castSucc f x)) := by
  -- Factor out f x from the sum
  rw [← Finset.mul_sum]
  congr 1
  -- Define g : ℕ → ℝ for the telescoping (extended with 0 outside [0, n])
  let g : ℕ → ℝ := fun k =>
    if h : k ≤ n then log (condExpFirstK (μs := μs) ⟨k, Nat.lt_succ_of_le h⟩ f x) else 0
  -- The sum ∑_{i=0}^{n-1} (g(i+1) - g(i)) = g(n) - g(0) by Finset.sum_range_sub
  have hg_tele : ∑ i ∈ Finset.range n, (g (i + 1) - g i) = g n - g 0 :=
    Finset.sum_range_sub g n
  -- Convert Fin sum to range sum
  have hsum_convert : ∑ i : Fin n, (log (condExpFirstK (μs := μs) i.succ f x) -
                                     log (condExpFirstK (μs := μs) i.castSucc f x)) =
      ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
    -- First show each term equals g (↑i + 1) - g ↑i
    have hterm : ∀ i : Fin n, log (condExpFirstK (μs := μs) i.succ f x) -
                               log (condExpFirstK (μs := μs) i.castSucc f x) =
                              g (↑i + 1) - g ↑i := by
      intro i
      simp only [g]
      have hi1 : ↑i + 1 ≤ n := i.isLt
      have hi0 : (i : ℕ) ≤ n := Nat.le_of_lt i.isLt
      simp only [hi1, hi0, dite_true]
      congr
    -- Rewrite using hterm, then apply Fin.sum_univ_eq_sum_range
    simp only [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
  rw [hsum_convert, hg_tele]
  -- Simplify g(n) and g(0) using boundary lemmas
  simp only [g, le_refl, dite_true, Nat.zero_le]
  have hgn : log (condExpFirstK (μs := μs) ⟨n, Nat.lt_succ_self n⟩ f x) = log (f x) := by
    congr 1
    have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [this, condExpFirstK_last]
  have hg0 : log (condExpFirstK (μs := μs) ⟨0, Nat.zero_lt_succ n⟩ f x) = log (∫ z, f z ∂(Measure.pi μs)) := by
    congr 1
  rw [hgn, hg0]

end SubAddEnt

end
