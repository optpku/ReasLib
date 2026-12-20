/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import ReasLib.Probability.Distributions.RealRademacher
import ReasLib.StatisticalLearning.GaussianLSI.Entropy
import ReasLib.StatisticalLearning.GaussianLSI.TwoPoint
import ReasLib.StatisticalLearning.GaussianPoincare.Limit

/-!
# Bernoulli Log-Sobolev Inequality

This file proves entropy tensorization and the Bernoulli log-Sobolev inequality for
the uniform Boolean cube, then transfers the inequality to normalized Rademacher sums.

## Main definitions

* `flipCoord j ε`: Flip the j-th coordinate of ε, replacing ε_j with -ε_j
* `bernoulliUniform n`: The uniform measure on {±1}^n (balanced Bernoulli product)
* `signValue`: Maps Bool to ±1 ∈ ℝ

## Main results

* `han_inequality`: Han's subadditivity for entropy on the hypercube:
  Ent_μ(h²) ≤ Σⱼ E_μ[Ent^(j)(h²)] where Ent^(j) is the conditional two-point entropy
* `bernoulli_logSobolev`: For any h : {±1}^n → ℝ,
  Ent_μ(h²) ≤ (1/2) · E_μ[Σⱼ (h(ε) - h(flip_j ε))²]
* `bernoulli_logSobolev_continuous` bounds the entropy of the square of a continuous
  test function under the normalized Rademacher sum law.
* `bernoulli_logSobolev_app` specializes this bound to compactly supported C² tests.

The tensorization proof uses induction on the dimension, with the last-coordinate
entropy chain rule and joint midpoint convexity. The scalar Rothaus estimate
then bounds each conditional gap by the corresponding squared flip difference.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

noncomputable section

namespace BernoulliLSI

/-!
## Sign values and coordinate flips
-/

/-- Map Bool to ±1 ∈ ℝ: True ↦ +1, False ↦ -1 -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

/-- The Boolean value `true` has sign `1`. -/
@[simp] theorem signValue_true : signValue true = 1 := rfl

/-- The Boolean value `false` has sign `-1`. -/
@[simp] theorem signValue_false : signValue false = -1 := rfl

/-- Sign values are ±1, so their square is 1 -/
@[simp] theorem signValue_sq (b : Bool) : (signValue b)^2 = 1 := by
  cases b <;> simp [signValue]

/-- The sign of the negated value -/
@[simp] theorem signValue_not (b : Bool) : signValue (!b) = -signValue b := by
  cases b <;> simp [signValue]

variable {n : ℕ}

/-- Flip the j-th coordinate: ε^(j) has ε_j replaced by ¬ε_j -/
def flipCoord (j : Fin n) (ε : Fin n → Bool) : Fin n → Bool :=
  update ε j (!ε j)

/-- Flipping the same coordinate twice returns the original -/
theorem flipCoord_involutive (j : Fin n) : flipCoord j ∘ flipCoord j = id := by
  ext ε i
  simp only [comp_apply, id_eq, flipCoord]
  by_cases h : i = j
  · subst h; simp only [update_self, Bool.not_not]
  · rw [update_of_ne h, update_of_ne h]

/-- The j-th coordinate after flip -/
@[simp] theorem flipCoord_same (j : Fin n) (ε : Fin n → Bool) :
    (flipCoord j ε) j = !ε j := by
  simp [flipCoord]

/-- Other coordinates are unchanged after flip -/
theorem flipCoord_noteq (j i : Fin n) (ε : Fin n → Bool) (h : i ≠ j) :
    (flipCoord j ε) i = ε i := by
  simp only [flipCoord, update_of_ne h]

/-!
## Bernoulli measure on the hypercube

The uniform measure on {±1}^n is the counting measure normalized by 2^n.
-/

/-- The uniform measure on Fin n → Bool (representing {±1}^n).
    Each point has probability 1/2^n. -/
def bernoulliUniform (n : ℕ) : Measure (Fin n → Bool) :=
  ((Finset.univ : Finset (Fin n → Bool)).card : ℝ≥0∞)⁻¹ • Measure.count

/-- The number of elements in Fin n → Bool is 2^n -/
theorem card_fin_bool (n : ℕ) : Finset.card (Finset.univ : Finset (Fin n → Bool)) = 2^n := by
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- The Bernoulli uniform measure is a probability measure -/
instance instIsProbabilityMeasureBernoulliUniform (n : ℕ) :
    IsProbabilityMeasure (bernoulliUniform n) := by
  constructor
  unfold bernoulliUniform
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Measure.count_apply_finite Set.univ Set.finite_univ]
  simp only [Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.inv_mul_cancel]
  · -- 2^n ≠ 0
    apply pow_ne_zero
    norm_num
  · -- 2^n ≠ ⊤
    exact ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

/-- The measure is invariant under coordinate flips -/
theorem bernoulli_flip_invariance (j : Fin n) :
    (bernoulliUniform n).map (flipCoord j) = bernoulliUniform n := by
  -- flipCoord j is a bijection (involutive) and count is invariant under bijections
  unfold bernoulliUniform
  have hinv : (flipCoord j).Involutive := fun ε => by
    simp only [flipCoord]
    ext i
    by_cases h : i = j
    · subst h; simp only [update_self, Bool.not_not]
    · rw [update_of_ne h, update_of_ne h]
  rw [Measure.map_smul _ (measurable_of_finite (flipCoord j)).aemeasurable]
  congr 1
  -- Show count measure is invariant under bijection
  ext s hs
  have hmeas : Measurable (flipCoord j) := measurable_of_finite _
  rw [Measure.map_apply hmeas hs]
  have hs1 : (flipCoord j ⁻¹' s).Finite := Set.toFinite _
  have hs2 : s.Finite := Set.toFinite _
  rw [Measure.count_apply_finite _ hs1]
  rw [Measure.count_apply_finite _ hs2]
  -- Need: hs1.toFinset.card = hs2.toFinset.card
  -- This follows from bijection: preimage of s under bijection has same cardinality
  have h_eq : hs1.toFinset = hs2.toFinset.image (flipCoord j) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨flipCoord j x, hx, hinv x⟩
    · rintro ⟨y, hy, rfl⟩
      convert hy using 1
      exact hinv y
  rw [h_eq, Finset.card_image_of_injective _ hinv.injective]

/-- Integral over bernoulliUniform equals sum divided by 2^n.
    This is the fundamental property of the uniform measure on finite types. -/
theorem bernoulli_integral_eq_sum {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∫ ε, f ε ∂(bernoulliUniform n) = (∑ ε : Fin n → Bool, f ε) / 2^n := by
  unfold bernoulliUniform
  rw [integral_smul_measure]
  rw [MeasureTheory.integral_fintype (Integrable.of_finite : Integrable f Measure.count)]
  rw [card_fin_bool n]
  simp only [Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, count_real_singleton, one_mul]
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  ring

/-- Sum over Fin (n+1) → Bool decomposes as sum over slices by the last coordinate. -/
private theorem sum_fin_succ_bool_eq_sum_snoc {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    ∑ ε : Fin (n+1) → Bool, f ε =
    ∑ ε' : Fin n → Bool, (f (Fin.snoc ε' true) + f (Fin.snoc ε' false)) := by
  -- Use Fin.snocEquiv: (Fin (n+1) → α) ≃ α × (Fin n → α) at last position
  -- But we need (Fin n → α) × α, so use Prod.swap
  let h_equiv : (Fin (n+1) → Bool) ≃ (Fin n → Bool) × Bool :=
    (Fin.snocEquiv (fun _ => Bool)).symm.trans (Equiv.prodComm _ _)
  calc ∑ ε : Fin (n+1) → Bool, f ε
      = ∑ p : (Fin n → Bool) × Bool, f (h_equiv.symm p) := by
          rw [Fintype.sum_equiv h_equiv.symm]
          simp
    _ = ∑ ε' : Fin n → Bool, ∑ b : Bool, f (h_equiv.symm (ε', b)) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ ε' : Fin n → Bool, (f (h_equiv.symm (ε', true)) + f (h_equiv.symm (ε', false))) := by
          congr 1
          ext ε'
          simp only [Fintype.sum_bool]
    _ = ∑ ε' : Fin n → Bool, (f (Fin.snoc ε' true) + f (Fin.snoc ε' false)) := by
          congr 1

/-- Integral over bernoulliUniform (n+1) splits into average over slices.
    This expresses that summing over (Fin (n+1) → Bool) equals summing over
    pairs (ε', b) with ε' : Fin n → Bool and b : Bool, weighted by 1/2 each. -/
theorem bernoulli_integral_succ_split {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    ∫ ε, f ε ∂(bernoulliUniform (n+1)) =
    ∫ ε', (f (Fin.snoc ε' true) + f (Fin.snoc ε' false)) / 2 ∂(bernoulliUniform n) := by
  rw [bernoulli_integral_eq_sum, bernoulli_integral_eq_sum]
  rw [sum_fin_succ_bool_eq_sum_snoc]
  rw [pow_succ]
  rw [Finset.sum_div]
  -- Goal: ∑ i, (f true + f false) / (2^n * 2) = (∑ i, (f true + f false) / 2) / 2^n
  -- Rewrite RHS: (∑ (x/2)) / 2^n = ∑ (x / (2 * 2^n)) = ∑ (x / (2^n * 2))
  rw [Finset.sum_div]
  congr 1
  ext i
  ring

/-! ## Coordinate-flip energy -/

/-- The sum over all coordinate differences -/
def gradientNormSq (n : ℕ) (h : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, (h ε - h (flipCoord j ε))^2

/-!
## Coordinate decomposition
-/

/-- The sum over coordinates decomposes: first n coordinates plus the last one -/
theorem gradientNormSq_succ_decomposition {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ)
    (ε : Fin (n + 1) → Bool) :
    gradientNormSq (n + 1) h ε =
    (∑ j : Fin n, (h ε - h (flipCoord (Fin.castSucc j) ε))^2) +
    (h ε - h (flipCoord (Fin.last n) ε))^2 := by
  simp only [gradientNormSq]
  rw [Fin.sum_univ_castSucc]

/-- Flipping the last coordinate swaps true/false -/
theorem flipCoord_last_snoc {n : ℕ} (ε' : Fin n → Bool) (b : Bool) :
    flipCoord (Fin.last n) (Fin.snoc ε' b) = Fin.snoc ε' (!b) := by
  ext i
  by_cases h : i = Fin.last n
  · simp only [h, flipCoord_same, Fin.snoc_last]
  · have hi : i.val < n := by
      have hlt := i.isLt
      have hne : i.val ≠ n := by
        intro heq
        apply h; ext; simp [Fin.last, heq]
      omega
    have hne' : i ≠ Fin.last n := fun heq => h heq
    rw [flipCoord_noteq (Fin.last n) i _ hne']
    simp only [Fin.snoc, hi, ↓reduceDIte]

/-- Flipping a coordinate in the first n doesn't affect the last coordinate -/
theorem flipCoord_castSucc_snoc {n : ℕ} (j : Fin n) (ε' : Fin n → Bool) (b : Bool) :
    flipCoord (Fin.castSucc j) (Fin.snoc ε' b) = Fin.snoc (flipCoord j ε') b := by
  ext i
  by_cases hi_last : i = Fin.last n
  · -- i is the last index
    simp only [hi_last, Fin.snoc_last]
    have hne : Fin.last n ≠ Fin.castSucc j := by
      intro heq
      have hval : (Fin.last n).val = (Fin.castSucc j).val := congrArg Fin.val heq
      simp only [Fin.last, Fin.val_castSucc] at hval
      omega
    rw [flipCoord_noteq (Fin.castSucc j) (Fin.last n) _ hne]
    simp [Fin.snoc]
  · -- i is not the last index
    have hi : i.val < n := by
      have hlt := i.isLt
      have hne : i.val ≠ n := by
        intro heq
        apply hi_last; ext; simp [Fin.last, heq]
      omega
    by_cases hj : i = Fin.castSucc j
    · -- i = castSucc j
      subst hj
      simp only [flipCoord_same, Fin.snoc]
      have hi' : (Fin.castSucc j).val < n := by simp [Fin.val_castSucc]
      simp only [hi', ↓reduceDIte]
      -- Need to show !ε'(castLT (castSucc j)) = flipCoord j ε' (castLT (castSucc j))
      have hcast_eq : Fin.castLT (Fin.castSucc j) hi' = j := by
        ext; simp [Fin.castLT, Fin.castSucc]
      simp only [hcast_eq, flipCoord_same, cast_eq]
    · -- i ≠ castSucc j
      have hne' : i ≠ Fin.castSucc j := hj
      rw [flipCoord_noteq (Fin.castSucc j) i _ hne']
      simp only [Fin.snoc, hi, ↓reduceDIte]
      have hj' : Fin.castLT i hi ≠ j := by
        intro heq
        apply hj
        ext
        simp only [Fin.val_castSucc]
        exact congrArg Fin.val heq
      rw [flipCoord_noteq j (Fin.castLT i hi) _ hj']

/-- The gradient sum splits into individual coordinate contributions -/
theorem integral_gradientNormSq_eq_sum {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    ∫ ε, gradientNormSq n h ε ∂(bernoulliUniform n) =
    ∑ j : Fin n, ∫ ε, (h ε - h (flipCoord j ε))^2 ∂(bernoulliUniform n) := by
  simp only [gradientNormSq]
  rw [integral_finsetSum]
  intro j _
  apply Integrable.of_finite

/-! ## Conditional entropy -/

/-- The two-point entropy for coordinate j given all other coordinates.
    This is the entropy of the function (h(ε_{-j}, true)², h(ε_{-j}, false)²)
    under the uniform distribution on {true, false}. -/
def twoPointEntropyCoord {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ)
    (ε : Fin n → Bool) : ℝ :=
  LogSobolev.twoPointEnt ((h ε)^2) ((h (flipCoord j ε))^2)

/-- For any real-valued `h`, the conditional entropy of `h²` along coordinate `j`
is at most half the squared difference of `h` across the flip. -/
theorem twoPointEntropyCoord_le_gradientTerm {n : ℕ} (j : Fin n)
    (h : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) :
    twoPointEntropyCoord j h ε ≤ (h ε - h (flipCoord j ε))^2 / 2 := by
  have hsq : (|h ε| - |h (flipCoord j ε)|)^2 ≤ (h ε - h (flipCoord j ε))^2 :=
    sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)
  calc
    twoPointEntropyCoord j h ε
        ≤ (sqrt ((h ε)^2) - sqrt ((h (flipCoord j ε))^2))^2 / 2 :=
      LogSobolev.two_point_entropy_le_sq_sqrt_sub_of_nonneg (sq_nonneg _) (sq_nonneg _)
    _ ≤ (h ε - h (flipCoord j ε))^2 / 2 := by
      rw [sqrt_sq_eq_abs, sqrt_sq_eq_abs]
      exact div_le_div_of_nonneg_right hsq (by norm_num)

/-- For nonnegative `h`, the entropy of its two squared values on a last-coordinate
fiber is at most half the squared difference of its two values. -/
theorem two_point_rothaus_bound {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ)
    (hh_nn : ∀ ε, 0 ≤ h ε)
    (ε' : Fin n → Bool) :
    let a := (h (Fin.snoc ε' true))^2
    let b := (h (Fin.snoc ε' false))^2
    (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) ≤
      (h (Fin.snoc ε' true) - h (Fin.snoc ε' false))^2 / 2 := by
  simpa only [twoPointEntropyCoord, LogSobolev.twoPointEnt, flipCoord_last_snoc, Bool.not_true]
    using twoPointEntropyCoord_le_gradientTerm (Fin.last n) h (Fin.snoc ε' true)

/-- The two-point entropy is always nonnegative (consequence of Jensen) -/
theorem twoPointEntropyCoord_nonneg {n : ℕ} (j : Fin n) (h : (Fin n → Bool) → ℝ)
    (ε : Fin n → Bool) :
    0 ≤ twoPointEntropyCoord j h ε :=
  LogSobolev.twoPointEnt_nonneg _ _ (sq_nonneg _) (sq_nonneg _)

/-- The average two-point entropy over all ε is bounded by the average gradient term -/
private theorem avg_twoPointEntropyCoord_le {n : ℕ} (j : Fin n)
    (h : (Fin n → Bool) → ℝ) :
    ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform n) ≤
    ∫ ε, (h ε - h (flipCoord j ε))^2 / 2 ∂(bernoulliUniform n) := by
  apply integral_mono_of_nonneg
  · -- The two-point entropy is nonneg (a.e.)
    filter_upwards with ε
    exact twoPointEntropyCoord_nonneg j h ε
  · -- The RHS is integrable
    apply Integrable.of_finite
  · -- Pointwise bound
    apply Eventually.of_forall
    intro ε
    exact twoPointEntropyCoord_le_gradientTerm j h ε

/-- The total two-point entropy summed over all coordinates -/
def totalTwoPointEntropy {n : ℕ} (h : (Fin n → Bool) → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ j : Fin n, twoPointEntropyCoord j h ε

/-- The conditional mean given all but the last coordinate -/
def condMeanLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (ε' : Fin n → Bool) : ℝ :=
  (f (Fin.snoc ε' true) + f (Fin.snoc ε' false)) / 2

/-- Two-point entropy for the last coordinate, given ε' -/
def twoPointEntropyLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (ε' : Fin n → Bool) : ℝ :=
  LogSobolev.twoPointEnt (f (Fin.snoc ε' true)) (f (Fin.snoc ε' false))

/-- The last-coordinate gap equals the gap between the value at either point
of the fiber and the value at its flip. -/
theorem twoPointEntropyLast_eq_coord {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyLast f ε' =
    let ε := Fin.snoc ε' b
    let a := f ε
    let c := f (flipCoord (Fin.last n) ε)
    (a * log a + c * log c) / 2 - (a + c) / 2 * log ((a + c) / 2) := by
  change twoPointEntropyLast f ε' =
    LogSobolev.twoPointEnt (f (Fin.snoc ε' b)) (f (flipCoord (Fin.last n) (Fin.snoc ε' b)))
  rw [flipCoord_last_snoc]
  cases b
  · exact LogSobolev.twoPointEnt_comm _ _
  · rfl

/-- Integral over n+1 dimensional cube equals integral of condMeanLast over n -/
theorem integral_eq_integral_condMeanLast {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ε, f ε ∂(bernoulliUniform (n+1)) = ∫ ε', condMeanLast f ε' ∂(bernoulliUniform n) := by
  rw [bernoulli_integral_succ_split]
  congr 1

/-- f log f integral decomposition over the last coordinate -/
private theorem integral_flogf_decomp {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ε, f ε * log (f ε) ∂(bernoulliUniform (n+1)) =
    ∫ ε', (f (Fin.snoc ε' true) * log (f (Fin.snoc ε' true)) +
           f (Fin.snoc ε' false) * log (f (Fin.snoc ε' false))) / 2 ∂(bernoulliUniform n) := by
  rw [bernoulli_integral_succ_split]

/-- Entropy on the successor cube is the average last-coordinate entropy gap
plus the entropy of the conditional mean on the smaller cube. -/
theorem entropy_chain_rule_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform (n + 1)) f =
    ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) +
    LogSobolev.entropy (bernoulliUniform n) (condMeanLast f) := by
  -- Unfold entropy on both sides
  unfold LogSobolev.entropy
  -- Use the integral decomposition lemmas
  rw [integral_flogf_decomp, integral_eq_integral_condMeanLast]
  -- The key is to combine the twoPointEntropyLast and entropy of condMeanLast correctly
  -- Algebraic manipulation
  have key : ∀ ε' : Fin n → Bool,
      (f (Fin.snoc ε' true) * log (f (Fin.snoc ε' true)) +
       f (Fin.snoc ε' false) * log (f (Fin.snoc ε' false))) / 2 =
      twoPointEntropyLast f ε' + condMeanLast f ε' * log (condMeanLast f ε') := by
    intro ε'
    unfold twoPointEntropyLast LogSobolev.twoPointEnt condMeanLast
    ring
  rw [show (fun ε' => (f (Fin.snoc ε' true) * log (f (Fin.snoc ε' true)) +
           f (Fin.snoc ε' false) * log (f (Fin.snoc ε' false))) / 2) =
      (fun ε' => twoPointEntropyLast f ε' + condMeanLast f ε' * log (condMeanLast f ε'))
    from funext key]
  rw [integral_add Integrable.of_finite Integrable.of_finite]
  ring

/-- Sum of two-point entropies is nonnegative -/
theorem sum_twoPointEntropyCoord_nonneg {n : ℕ} (h : (Fin n → Bool) → ℝ)
    (ε : Fin n → Bool) :
    0 ≤ ∑ j : Fin n, twoPointEntropyCoord j h ε := by
  apply Finset.sum_nonneg
  intro j _
  exact twoPointEntropyCoord_nonneg j h ε

/-! ## Conditional averaging and entropy tensorization -/

/-- twoPointEntropyLast of h² equals LogSobolev.twoPointEnt of the squared values -/
theorem twoPointEntropyLast_hsq_eq {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    twoPointEntropyLast (fun ε => (h ε)^2) ε' =
    LogSobolev.twoPointEnt ((h (Fin.snoc ε' true))^2) ((h (Fin.snoc ε' false))^2) := by
  rfl

/-- twoPointEntropyCoord at last coordinate equals twoPointEntropyLast -/
theorem twoPointEntropyCoord_last_eq_twoPointEntropyLast {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ)
    (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' b) =
    LogSobolev.twoPointEnt ((h (Fin.snoc ε' true))^2) ((h (Fin.snoc ε' false))^2) := by
  rw [twoPointEntropyCoord, flipCoord_last_snoc]
  cases b
  · exact LogSobolev.twoPointEnt_comm _ _
  · rfl

/-- Averaging the last-coordinate gap of `h²` over the two bits returns its
conditional entropy on that fiber. -/
private theorem avg_twoPointEntropyCoord_last {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    (twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' true) +
     twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' false)) / 2 =
    twoPointEntropyLast (fun ε => (h ε)^2) ε' := by
  rw [twoPointEntropyCoord_last_eq_twoPointEntropyLast h ε' true]
  rw [twoPointEntropyCoord_last_eq_twoPointEntropyLast h ε' false]
  rw [twoPointEntropyLast_hsq_eq]
  ring

/-- Slice function: h restricted to last coordinate being true -/
def sliceTrue {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ε' => h (Fin.snoc ε' true)

/-- Slice function: h restricted to last coordinate being false -/
def sliceFalse {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ε' => h (Fin.snoc ε' false)

/-- twoPointEntropyCoord at castSucc j equals the coord for the slice -/
theorem twoPointEntropyCoord_castSucc_eq_slice {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) (b : Bool) :
    twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' b) =
    twoPointEntropyCoord j (if b then sliceTrue h else sliceFalse h) ε' := by
  cases b
  · -- false case: if false = true then ... else ... becomes sliceFalse
    simp only [twoPointEntropyCoord, flipCoord_castSucc_snoc, sliceFalse,
               Bool.false_eq_true, if_false]
  · -- true case: if true = true then ... else ... becomes sliceTrue
    simp only [twoPointEntropyCoord, flipCoord_castSucc_snoc, sliceTrue, if_true]

/-- Average of twoPointEntropyCoord at castSucc j equals average of slices -/
theorem avg_twoPointEntropyCoord_castSucc {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    (twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' true) +
     twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' false)) / 2 =
    (twoPointEntropyCoord j (sliceTrue h) ε' + twoPointEntropyCoord j (sliceFalse h) ε') / 2 := by
  rw [twoPointEntropyCoord_castSucc_eq_slice j h ε' true]
  rw [twoPointEntropyCoord_castSucc_eq_slice j h ε' false]
  simp only [if_true, Bool.false_eq_true, if_false]

/-- The root-mean-square of the two values of `h` on a last-coordinate fiber. -/
def condMeanSqrt {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun ε' => sqrt ((h (Fin.snoc ε' true))^2 + (h (Fin.snoc ε' false))^2) / sqrt 2

/-- The conditional root-mean-square is nonnegative on every last-coordinate fiber. -/
theorem condMeanSqrt_nonneg {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ)
    (ε' : Fin n → Bool) : 0 ≤ condMeanSqrt h ε' := by
  unfold condMeanSqrt
  apply div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

/-- The conditional mean of `h²` equals the square of its conditional root-mean-square. -/
theorem condMeanLast_eq_condMeanSqrt_sq {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    condMeanLast (fun ε => (h ε)^2) ε' = (condMeanSqrt h ε')^2 := by
  unfold condMeanLast condMeanSqrt
  simp only [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
  have hsum_nn : 0 ≤ (h (Fin.snoc ε' true))^2 + (h (Fin.snoc ε' false))^2 := by positivity
  rw [sq_sqrt hsum_nn]

/-- Joint convexity bound for twoPointEntropyCoord applied to condMeanSqrt -/
theorem twoPointEntropyCoord_condMeanSqrt_le {n : ℕ} (j : Fin n)
    (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    twoPointEntropyCoord j (condMeanSqrt h) ε' ≤
    (twoPointEntropyCoord j (sliceTrue h) ε' + twoPointEntropyCoord j (sliceFalse h) ε') / 2 := by
  -- Use joint convexity of LogSobolev.twoPointEnt
  unfold twoPointEntropyCoord
  set a₀ := (sliceTrue h ε')^2 with ha₀
  set a₁ := (sliceTrue h (flipCoord j ε'))^2 with ha₁
  set b₀ := (sliceFalse h ε')^2 with hb₀
  set b₁ := (sliceFalse h (flipCoord j ε'))^2 with hb₁
  have ha₀_nn : 0 ≤ a₀ := sq_nonneg _
  have ha₁_nn : 0 ≤ a₁ := sq_nonneg _
  have hb₀_nn : 0 ≤ b₀ := sq_nonneg _
  have hb₁_nn : 0 ≤ b₁ := sq_nonneg _
  -- condMeanSqrt h ε' squared equals (a₀ + b₀)/2
  have hcond_sq : (condMeanSqrt h ε')^2 = (a₀ + b₀) / 2 := by
    unfold condMeanSqrt
    simp only [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
    have hsum_nn : 0 ≤ (h (Fin.snoc ε' true))^2 + (h (Fin.snoc ε' false))^2 := by positivity
    rw [sq_sqrt hsum_nn]
    simp only [sliceTrue, sliceFalse] at ha₀ hb₀
    rw [← ha₀, ← hb₀]
  have hcond_flip_sq : (condMeanSqrt h (flipCoord j ε'))^2 = (a₁ + b₁) / 2 := by
    unfold condMeanSqrt
    simp only [div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
    have hsum_nn : 0 ≤ (h (Fin.snoc (flipCoord j ε') true))^2 +
                       (h (Fin.snoc (flipCoord j ε') false))^2 := by positivity
    rw [sq_sqrt hsum_nn]
    simp only [sliceTrue, sliceFalse] at ha₁ hb₁
    rw [← ha₁, ← hb₁]
  rw [hcond_sq, hcond_flip_sq]
  -- Now apply LogSobolev.twoPointEnt_midpoint_convex
  have h_conv := LogSobolev.twoPointEnt_midpoint_convex a₀ b₀ a₁ b₁ ha₀_nn hb₀_nn ha₁_nn hb₁_nn
  -- h_conv: LogSobolev.twoPointEnt ((a₀+b₀)/2) ((a₁+b₁)/2) ≤ (LogSobolev.twoPointEnt a₀ a₁ + LogSobolev.twoPointEnt b₀ b₁) / 2
  change LogSobolev.twoPointEnt ((a₀ + b₀) / 2) ((a₁ + b₁) / 2) ≤
    (LogSobolev.twoPointEnt a₀ a₁ + LogSobolev.twoPointEnt b₀ b₁) / 2
  exact h_conv

/-- Han's inequality for the uniform Boolean cube bounds the entropy of `h²`
by the sum of its expected conditional two-point entropies. -/
theorem han_inequality {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (h ε)^2) ≤
    ∑ j : Fin n, ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform n) := by
  -- Proof by induction on n
  induction n with
  | zero =>
    -- For n = 0, both sides are 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    -- LHS: entropy of constant function = 0
    have hconst : ∀ ε₁ ε₂ : Fin 0 → Bool, ε₁ = ε₂ := fun ε₁ ε₂ => by
      ext i; exact Fin.elim0 i
    have hval : ∃ c, ∀ ε, (h ε)^2 = c := ⟨(h default)^2, fun ε => by rw [hconst ε default]⟩
    obtain ⟨c, hc⟩ := hval
    simp only [hc]
    exact le_of_eq (LogSobolev.entropy_const (bernoulliUniform 0) c)
  | succ n ih =>
    -- For n+1, use chain rule decomposition
    -- Ent_{n+1}(h²) = E[twoPointEntropyLast (h²)] + Ent_n(condMeanLast (h²))

    -- Define the squared function
    set f := fun ε => (h ε)^2

    -- Step 1: Apply chain rule
    have hchain := entropy_chain_rule_succ f

    -- Step 2: Relate first term to twoPointEntropyCoord at last
    -- E[twoPointEntropyLast f] = E[twoPointEntropyCoord (last n) h]
    have hfirst : ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) =
        ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) := by
      rw [bernoulli_integral_succ_split]
      congr 1
      ext ε'
      rw [← avg_twoPointEntropyCoord_last h ε']

    -- Step 3: Relate condMeanLast f to (condMeanSqrt h)²
    have hcond_eq : condMeanLast f = fun ε' => (condMeanSqrt h ε')^2 := by
      ext ε'
      exact condMeanLast_eq_condMeanSqrt_sq h ε'

    -- Step 4: Apply IH to condMeanSqrt h (no nonnegativity hypothesis needed)
    have hih := ih (condMeanSqrt h)

    -- Step 5: Use convexity bound
    -- twoPointEntropyCoord j (condMeanSqrt h) ≤ (twoPointEntropyCoord j hT + ... hF)/2
    have hconv_bound : ∀ j : Fin n,
        ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n) ≤
        ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
      intro j
      -- Pointwise bound from joint convexity
      have hpw : ∀ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ≤
          (twoPointEntropyCoord j (sliceTrue h) ε' +
           twoPointEntropyCoord j (sliceFalse h) ε') / 2 :=
        twoPointEntropyCoord_condMeanSqrt_le j h
      -- Integrate
      calc ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n)
          ≤ ∫ ε', (twoPointEntropyCoord j (sliceTrue h) ε' +
                   twoPointEntropyCoord j (sliceFalse h) ε') / 2 ∂(bernoulliUniform n) := by
            apply integral_mono_of_nonneg
            · apply Eventually.of_forall; intro ε'
              exact twoPointEntropyCoord_nonneg j (condMeanSqrt h) ε'
            · exact Integrable.of_finite
            · exact Eventually.of_forall hpw
        _ = (∫ ε', twoPointEntropyCoord j (sliceTrue h) ε' ∂(bernoulliUniform n) +
             ∫ ε', twoPointEntropyCoord j (sliceFalse h) ε' ∂(bernoulliUniform n)) / 2 := by
            rw [integral_div, integral_add (Integrable.of_finite) (Integrable.of_finite)]
        _ = ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
            rw [bernoulli_integral_succ_split]
            -- Goal: (∫ sliceTrue + ∫ sliceFalse) / 2 = ∫ (castSucc true + castSucc false) / 2
            -- First simplify LHS
            have h_sliceTrue : ∫ ε', twoPointEntropyCoord j (sliceTrue h) ε' ∂(bernoulliUniform n) =
                ∫ ε', twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' true) ∂(bernoulliUniform n) := by
              apply integral_congr_ae
              filter_upwards with ε'
              rw [twoPointEntropyCoord_castSucc_eq_slice j h ε' true]
              simp only [ite_true]
            have h_sliceFalse : ∫ ε', twoPointEntropyCoord j (sliceFalse h) ε' ∂(bernoulliUniform n) =
                ∫ ε', twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' false) ∂(bernoulliUniform n) := by
              apply integral_congr_ae
              filter_upwards with ε'
              rw [twoPointEntropyCoord_castSucc_eq_slice j h ε' false]
              simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h_sliceTrue, h_sliceFalse]
            rw [← integral_add Integrable.of_finite Integrable.of_finite]
            rw [integral_div]

    -- Step 6: Sum over j < n
    have hsum_bound : ∑ j : Fin n, ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n) ≤
        ∑ j : Fin n, ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
      apply Finset.sum_le_sum
      intro j _
      exact hconv_bound j

    -- Step 7: Combine everything
    calc LogSobolev.entropy (bernoulliUniform (n + 1)) f
        = ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) +
          LogSobolev.entropy (bernoulliUniform n) (condMeanLast f) := hchain
      _ = ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) +
          LogSobolev.entropy (bernoulliUniform n) (fun ε' => (condMeanSqrt h ε')^2) := by
          rw [hfirst, hcond_eq]
      _ ≤ ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) +
          ∑ j : Fin n, ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n) := by
          exact add_le_add_right hih _
      _ ≤ ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) +
          ∑ j : Fin n, ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
          exact add_le_add_right hsum_bound _
      _ = ∑ j : Fin (n+1), ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform (n+1)) := by
          -- Split sum over Fin (n+1) into castSucc terms plus last term
          rw [Fin.sum_univ_castSucc]
          ring

/-! ## Bernoulli log-Sobolev inequality -/

/-- For every real-valued function `h` on the uniform Boolean cube, the entropy of
`h²` is at most half the expected sum of squared coordinate-flip differences. -/
theorem bernoulli_logSobolev (n : ℕ) (h : (Fin n → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (h ε)^2) ≤
    (1/2) * ∫ ε, gradientNormSq n h ε ∂(bernoulliUniform n) := by
  calc LogSobolev.entropy (bernoulliUniform n) (fun ε => (h ε)^2)
      ≤ ∑ j : Fin n, ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform n) := by
        exact han_inequality h
    _ ≤ ∑ j : Fin n, ∫ ε, (h ε - h (flipCoord j ε))^2 / 2 ∂(bernoulliUniform n) := by
        apply Finset.sum_le_sum
        intro j _
        exact avg_twoPointEntropyCoord_le j h
    _ = ∫ ε, ∑ j : Fin n, (h ε - h (flipCoord j ε))^2 / 2 ∂(bernoulliUniform n) := by
        rw [← integral_finsetSum]
        intro j _
        exact Integrable.of_finite
    _ = ∫ ε, (∑ j : Fin n, (h ε - h (flipCoord j ε))^2) / 2 ∂(bernoulliUniform n) := by
        congr 1
        ext ε
        rw [Finset.sum_div]
    _ = (1/2) * ∫ ε, ∑ j : Fin n, (h ε - h (flipCoord j ε))^2 ∂(bernoulliUniform n) := by
        rw [← integral_const_mul]
        congr 1
        ext ε
        ring
    _ = (1/2) * ∫ ε, gradientNormSq n h ε ∂(bernoulliUniform n) := by
        rfl

/-! ## Transport to normalized Rademacher sums -/

open EfronSteinApp GaussianPoincare

/-- Map from Boolean hypercube to Rademacher space: True ↦ 1, False ↦ -1. -/
def toRademacher {n : ℕ} (ε : Fin n → Bool) : RademacherSpace n :=
  fun i => signValue (ε i)

/-- Decode a point of the Rademacher product support, sending `1` to `true`
and `-1` to `false` coordinatewise. -/
def fromRademacher {n : ℕ} (x : RademacherSpace n)
    (_hx : ∀ i, x i = 1 ∨ x i = -1) : Fin n → Bool :=
  fun i => (x i = 1)

/-- toRademacher is injective -/
theorem toRademacher_injective (n : ℕ) : Function.Injective (toRademacher (n := n)) := by
  intro ε₁ ε₂ h
  ext i
  have hi : signValue (ε₁ i) = signValue (ε₂ i) := congrFun h i
  cases hb₁ : ε₁ i <;> cases hb₂ : ε₂ i <;> simp_all [signValue]
  · norm_num at hi
  · norm_num at hi

/-- Flipping coordinate j on Bool corresponds to negating coordinate j on Rademacher space -/
theorem toRademacher_flipCoord {n : ℕ} (j : Fin n) (ε : Fin n → Bool) :
    toRademacher (flipCoord j ε) = Function.update (toRademacher ε) j (-(toRademacher ε j)) := by
  ext i
  simp only [toRademacher, Function.update]
  by_cases h : i = j
  · subst h
    simp only [flipCoord_same, signValue_not, dif_pos]
  · simp only [dif_neg h]
    rw [flipCoord_noteq j i ε h]

/-- The Rademacher sum after coordinate flip equals the shifted sum -/
theorem rademacherSumProd_flip_eq_shifted {n : ℕ} [NeZero n] (j : Fin n)
    (x : RademacherSpace n) (_hx : x j = 1 ∨ x j = -1) :
    rademacherSumProd n (Function.update x j (-x j)) = rademacherSumShifted n j x := by
  rw [rademacherSumProd_update, rademacherSumShifted]
  ring

/-- toRademacher is measurable since Fin n → Bool is finite -/
theorem measurable_toRademacher {n : ℕ} : Measurable (toRademacher (n := n)) :=
  measurable_of_finite _

/-- rademacherSumProd is continuous since it's a linear combination of coordinate functions. -/
theorem continuous_rademacherSumProd (n : ℕ) : Continuous (rademacherSumProd n) := by
  unfold rademacherSumProd
  have hsum : Continuous (fun x : RademacherSpace n => ∑ i : Fin n, x i) := by
    apply continuous_finsetSum
    intro i _
    exact continuous_apply i
  exact hsum.const_smul ((√n)⁻¹)

/-- The coordinatewise sign encoding pushes the uniform Boolean cube law
forward to the Rademacher product law. -/
theorem bernoulliUniform_map_toRademacher {n : ℕ} :
    (bernoulliUniform n).map toRademacher = rademacherProductMeasure n := by
  -- Both measures are probability measures supported on {±1}^n with equal weights
  -- We prove equality by showing they agree on all measurable rectangles
  ext s hs
  -- Use induction on n via product measure structure
  induction n with
  | zero =>
    -- For n = 0, both spaces are singletons
    simp only [bernoulliUniform, rademacherProductMeasure, Measure.map_apply measurable_toRademacher hs]
    -- Simplify LHS: (1⁻¹ • count) = count since 1⁻¹ = 1 in ENNReal
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      pow_zero, Nat.cast_one, inv_one, one_smul]
    -- For n = 0, Measure.pi of empty gives Dirac at the unique point
    rw [Measure.pi_of_empty (fun _ : Fin 0 => rademacherRealMeasure)]
    -- Now: count (toRademacher⁻¹' s) = dirac (fun _ => 1) s
    -- The unique element of Fin 0 → Bool maps to fun _ => 1 under toRademacher
    have huniq : ∀ ε : Fin 0 → Bool, toRademacher ε = fun _ : Fin 0 => (1 : ℝ) := by
      intro ε; ext i; exact Fin.elim0 i
    -- The unique element of Fin 0 → ℝ
    have helem : (fun _ : Fin 0 => (1 : ℝ)) = (fun a : Fin 0 => isEmptyElim a) := by
      ext i; exact Fin.elim0 i
    by_cases h : (fun _ : Fin 0 => (1 : ℝ)) ∈ s
    · have hpre : toRademacher⁻¹' s = Set.univ := by
        ext ε; simp only [Set.mem_preimage, Set.mem_univ, huniq ε, h]
      rw [hpre]
      simp only [Measure.count_univ]
      rw [Measure.dirac_apply' _ hs]
      have hmem : (fun a : Fin 0 => isEmptyElim a) ∈ s := by rw [← helem]; exact h
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, pow_zero, Nat.cast_one]
      norm_cast
    · have hpre : toRademacher⁻¹' s = ∅ := by
        ext ε; simp only [Set.mem_preimage, Set.mem_empty_iff_false, huniq ε, h]
      rw [hpre, measure_empty]
      rw [Measure.dirac_apply' _ hs]
      have hnotmem : (fun a : Fin 0 => isEmptyElim a) ∉ s := by rw [← helem]; exact h
      simp only [Set.indicator_of_notMem hnotmem]
  | succ n ih =>
    -- Both measures are discrete probability measures with equal weights on {±1}^{n+1}
    -- Expand the LHS using map_apply
    simp only [Measure.map_apply measurable_toRademacher hs]
    -- Now: bernoulliUniform (n+1) (toRademacher⁻¹' s) = rademacherProductMeasure (n+1) s
    unfold bernoulliUniform
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Measure.smul_apply, smul_eq_mul]
    -- Rewrite using count on finite preimage
    rw [Measure.count_apply (measurable_toRademacher hs)]
    -- Step 1: Show (rademacherProductMeasure (n+1)) {toRademacher ε} = 2^{-(n+1)} for each ε
    have hsingleton : ∀ ε : Fin (n+1) → Bool,
        (rademacherProductMeasure (n+1)) {toRademacher ε} = ((2 : ℝ≥0∞)^(n+1))⁻¹ := by
      intro ε
      rw [← Set.univ_pi_singleton (toRademacher ε)]
      unfold rademacherProductMeasure
      rw [Measure.pi_pi (fun _ => rademacherRealMeasure)]
      -- Each factor is rademacherRealMeasure {toRademacher ε i} = 1/2
      have h_each : ∀ i : Fin (n+1), rademacherRealMeasure {toRademacher ε i} = 1/2 := by
        intro i
        unfold toRademacher signValue
        rw [rademacherRealMeasure_eq]
        simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp only [Set.indicator_apply, Set.mem_singleton_iff]
        by_cases hb : ε i
        · -- Case ε i = true, so value is 1
          simp only [hb]
          norm_num
        · -- Case ε i = false, so value is -1
          simp only [hb]
          norm_num
      simp_rw [h_each]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      -- (1/2)^(n+1) = (2^{n+1})⁻¹
      simp only [one_div, ENNReal.inv_pow]
    -- Key: Show that toRademacher is a bijection onto the support of rademacherProductMeasure
    -- and both measures assign weight 2^{-(n+1)} to each point
    have hrange_char : ∀ x : RademacherSpace (n+1),
        x ∈ Set.range toRademacher ↔ ∀ i, x i = 1 ∨ x i = -1 := by
      intro x
      constructor
      · rintro ⟨ε, rfl⟩ i
        unfold toRademacher signValue
        by_cases h : ε i <;> simp [h]
      · intro hx
        -- Construct the preimage
        use fun i => x i = 1
        ext i
        unfold toRademacher signValue
        simp only []
        cases hx i with
        | inl h => simp [h]
        | inr h => simp only [h, decide_eq_false (by linarith : ¬(-1 : ℝ) = 1)]; rfl
    -- The measure is concentrated on the range
    have hsupp : (rademacherProductMeasure (n+1)) (Set.range toRademacher)ᶜ = 0 := by
      -- Every coordinate is ±1 a.e., so a.e. x is in range
      have hae : ∀ᵐ x ∂(rademacherProductMeasure (n+1)), x ∈ Set.range toRademacher := by
        -- Use hrange_char: x ∈ range ↔ ∀ i, x i = 1 ∨ x i = -1
        simp only [hrange_char]
        -- Need to show: ∀ᵐ x, ∀ i, x i = 1 ∨ x i = -1
        rw [ae_all_iff]
        intro i
        exact coord_values_ae (n+1) i
      -- If a.e. x ∈ S, then μ(Sᶜ) = 0
      exact mem_ae_iff.mp hae
    have hsum : (rademacherProductMeasure (n+1)) s =
        ∑ ε : Fin (n+1) → Bool, (rademacherProductMeasure (n+1)) (s ∩ {toRademacher ε}) := by
      -- μ s = μ (s ∩ range) = ∑_{ε} μ (s ∩ {toRademacher ε})
      have heq : (rademacherProductMeasure (n+1)) s =
          (rademacherProductMeasure (n+1)) (s ∩ Set.range toRademacher) := by
        rw [← measure_inter_add_sdiff s (Set.finite_range toRademacher).measurableSet]
        have h0 : (rademacherProductMeasure (n+1)) (s \ Set.range toRademacher) = 0 := by
          apply measure_mono_null (Set.sdiff_subset_compl _ _) hsupp
        rw [h0, add_zero]
      rw [heq]
      -- range toRademacher = ⋃ ε, {toRademacher ε}
      have hrange_eq : Set.range toRademacher =
          ⋃ ε : Fin (n+1) → Bool, {toRademacher ε} := by
        ext x; simp only [Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff, eq_comm]
      rw [hrange_eq, Set.inter_iUnion]
      rw [measure_iUnion]
      · exact tsum_fintype _
      · -- Disjoint singletons
        intro i j hij
        simp only [Set.disjoint_iff]
        intro x ⟨h1, h2⟩
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at h1 h2
        have heq : toRademacher i = toRademacher j := h1.2.symm.trans h2.2
        exact hij (toRademacher_injective (n+1) heq)
      · -- Measurable singletons
        intro i
        exact hs.inter (measurableSet_singleton _)
    -- Now compute each term: μ(s ∩ {toRademacher ε}) = indicator(toRademacher ε ∈ s) * 2^{-(n+1)}
    have hterm : ∀ ε : Fin (n+1) → Bool, (rademacherProductMeasure (n+1)) (s ∩ {toRademacher ε}) =
        Set.indicator s (fun _ => ((2 : ℝ≥0∞)^(n+1))⁻¹) (toRademacher ε) := by
      intro ε
      by_cases h : toRademacher ε ∈ s
      · have heq : s ∩ {toRademacher ε} = {toRademacher ε} := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · exact And.right
          · intro hx; exact ⟨hx ▸ h, hx⟩
        rw [heq, hsingleton, Set.indicator_of_mem h]
      · have heq : s ∩ {toRademacher ε} = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hx hxs; exact h (hxs ▸ hx)
        rw [heq, measure_empty, Set.indicator_of_notMem h]
    simp_rw [hsum, hterm]
    -- ∑ ε, indicator s _ (toRademacher ε) = 2^{-(n+1)} * |toRademacher⁻¹' s|
    classical
    rw [Finset.sum_indicator_eq_sum_filter, Finset.sum_const]
    -- Convert nsmul to mul and relate cardinalities
    rw [nsmul_eq_mul, mul_comm]
    congr 1
    -- Show (toRademacher ⁻¹' s).encard = ↑(filter card)
    · -- The filter is equivalent to the preimage
      have hfinite : (toRademacher ⁻¹' s).Finite := Set.toFinite _
      have heq_card : (Finset.filter (fun i => toRademacher i ∈ s) Finset.univ).card =
          hfinite.toFinset.card := by
        congr 1
        ext ε
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
          Set.mem_preimage]
      rw [heq_card, hfinite.encard_eq_coe_toFinset_card]
      simp only [ENat.toENNReal_coe]
    -- Show (↑(2 ^ (n + 1)))⁻¹ = (2 ^ (n + 1))⁻¹
    · simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- The integral of f(S_n(toRademacher ε)) over bernoulliUniform equals
    the integral of f(S_n(x)) over rademacherProductMeasure. -/
theorem bernoulli_integral_eq_rademacher_integral {n : ℕ} [NeZero n]
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ε, f (rademacherSumProd n (toRademacher ε)) ∂(bernoulliUniform n) =
    ∫ x, f (rademacherSumProd n x) ∂(rademacherProductMeasure n) := by
  -- Use the measure equality and integral_map
  rw [← bernoulliUniform_map_toRademacher]
  rw [integral_map measurable_toRademacher.aemeasurable]
  -- f ∘ rademacherSumProd is continuous hence AEStronglyMeasurable
  exact (hf.comp (continuous_rademacherSumProd n)).aestronglyMeasurable

/-- The entropy of a squared continuous test is preserved by the Boolean cube sign encoding. -/
theorem entropy_bernoulli_eq_rademacher {n : ℕ} [NeZero n]
    {g : RademacherSpace n → ℝ} (hg : Continuous g) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (g (toRademacher ε))^2) =
    LogSobolev.entropy (rademacherProductMeasure n) (fun x => (g x)^2) := by
  -- Use the measure isomorphism: bernoulliUniform.map toRademacher = rademacherProductMeasure
  unfold LogSobolev.entropy
  -- The function g² is continuous, hence strongly measurable
  have hgsq : Continuous (fun x => (g x)^2) := hg.pow 2
  have hglog : Continuous (fun x => (g x)^2 * log ((g x)^2)) := hgsq.mul_log
  -- We show each integral part is equal using integral_map
  have h1 : ∫ x, (g x)^2 * log ((g x)^2) ∂(rademacherProductMeasure n) =
            ∫ ε, (g (toRademacher ε))^2 * log ((g (toRademacher ε))^2) ∂(bernoulliUniform n) := by
    rw [← bernoulliUniform_map_toRademacher]
    rw [integral_map measurable_toRademacher.aemeasurable hglog.aestronglyMeasurable]
  have h2 : ∫ x, (g x)^2 ∂(rademacherProductMeasure n) =
            ∫ ε, (g (toRademacher ε))^2 ∂(bernoulliUniform n) := by
    rw [← bernoulliUniform_map_toRademacher]
    rw [integral_map measurable_toRademacher.aemeasurable hgsq.aestronglyMeasurable]
  rw [h1, h2]

/-- The integrated coordinate-flip energy of a continuous test of the normalized
sum equals the sum of its expected squared shift differences under the Rademacher
product law. -/
theorem gradient_eq_sum_shifted {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ε, gradientNormSq n (fun ε' => f (rademacherSumProd n (toRademacher ε'))) ε
      ∂(bernoulliUniform n) =
    ∑ j : Fin n, ∫ x, (f (rademacherSumProd n x) - f (rademacherSumShifted n j x))^2
      ∂(rademacherProductMeasure n) := by
  -- Step 1: Expand gradientNormSq
  simp only [gradientNormSq]
  -- Step 2: Exchange integral and sum (integral of sum = sum of integrals for finite sums)
  rw [integral_finsetSum Finset.univ (fun j _ => Integrable.of_finite)]
  -- Step 3: For each term, show the integrand is the same after using flip-to-shifted correspondence
  congr 1
  ext j
  have hflip : ∀ ε, rademacherSumProd n (toRademacher (flipCoord j ε)) =
                   rademacherSumShifted n j (toRademacher ε) := by
    intro ε
    rw [toRademacher_flipCoord]
    apply rademacherSumProd_flip_eq_shifted
    -- Need to show toRademacher ε j = 1 ∨ toRademacher ε j = -1
    unfold toRademacher signValue
    simp only [ite_eq_left_iff, ite_eq_right_iff]
    by_cases h : ε j
    · left; simp [h]
    · right; simp [h]
  -- Rewrite the integrand
  have heq : ∀ ε, (f (rademacherSumProd n (toRademacher ε)) -
                  f (rademacherSumProd n (toRademacher (flipCoord j ε))))^2 =
                 (f (rademacherSumProd n (toRademacher ε)) -
                  f (rademacherSumShifted n j (toRademacher ε)))^2 := by
    intro ε; rw [hflip]
  simp_rw [heq]
  -- Step 4: Transfer integral from bernoulliUniform to rademacherProductMeasure
  -- Use bernoulliUniform_map_toRademacher and integral_map (in symmetric form)
  symm
  rw [← bernoulliUniform_map_toRademacher]
  -- The integrand is continuous, hence AEStronglyMeasurable
  have hcont_sum : Continuous (rademacherSumProd n) := continuous_rademacherSumProd n
  have hcont_shifted : Continuous (rademacherSumShifted n j) := by
    unfold rademacherSumShifted
    apply Continuous.sub hcont_sum
    apply Continuous.div_const
    exact continuous_const.mul (continuous_apply j)
  have hcont_integrand : Continuous (fun x => (f (rademacherSumProd n x) -
                                               f (rademacherSumShifted n j x))^2) := by
    apply Continuous.pow
    apply Continuous.sub (hf.comp hcont_sum) (hf.comp hcont_shifted)
  rw [integral_map measurable_toRademacher.aemeasurable hcont_integrand.aestronglyMeasurable]

/-- The entropy of a squared continuous test under the normalized sum law equals
the entropy of the squared composed test under the Rademacher product law. -/
theorem entropy_map_eq {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Continuous f) :
    LogSobolev.entropy (rademacherLaw n).toMeasure (fun x => (f x)^2) =
    LogSobolev.entropy (rademacherProductMeasure n) (fun x => (f (rademacherSumProd n x))^2) := by
  -- The law of S_n is the pushforward of the product measure
  -- Entropy(μ.map g)(φ) = Entropy(μ)(φ ∘ g) by the pushforward property
  rw [rademacherLaw_toMeasure]
  unfold LogSobolev.entropy
  have hmeas : Measurable (rademacherSumProd n) := measurable_rademacherSumProd n
  have haem : AEMeasurable (rademacherSumProd n) (rademacherProductMeasure n) := hmeas.aemeasurable
  -- For the integrands, we need AEStronglyMeasurable
  have hfsq : Continuous (fun x => (f x)^2) := hf.pow 2
  have hlog : Continuous (fun x => (f x)^2 * Real.log ((f x)^2)) :=
    hfsq.mul_log
  -- Both integrals are over finite measures, so use integral_map
  congr 1
  · -- The f*log(f) integral
    rw [integral_map haem hlog.aestronglyMeasurable]
  · -- The mean integral
    congr 1
    · rw [integral_map haem hfsq.aestronglyMeasurable]
    · rw [integral_map haem hfsq.aestronglyMeasurable]

/-- For a continuous test `f`, the entropy of `f²` under the normalized sum law of
`n + 1` independent Rademacher signs is at most half the sum of the expected
squared changes in `f` when each sign is flipped. -/
theorem bernoulli_logSobolev_continuous {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2) ≤
    (1/2) * ∑ i : Fin (n + 1), ∫ x,
        (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
          ∂rademacherProductMeasure (n + 1) := by
  -- Step 1: Transfer entropy from rademacherLaw to rademacherProductMeasure
  rw [entropy_map_eq hf]
  -- Step 2: Transfer from rademacherProductMeasure to bernoulliUniform via toRademacher
  have hg_cont : Continuous (fun x => f (rademacherSumProd (n + 1) x)) :=
    hf.comp (continuous_rademacherSumProd (n + 1))
  rw [← entropy_bernoulli_eq_rademacher hg_cont]
  -- Step 3: Apply the discrete Bernoulli log-Sobolev inequality
  have hbound := bernoulli_logSobolev (n + 1)
    (fun ε => f (rademacherSumProd (n + 1) (toRademacher ε)))
  -- Step 4: Transform the RHS to the sum of squared differences
  calc LogSobolev.entropy (bernoulliUniform (n + 1))
        (fun ε => (f (rademacherSumProd (n + 1) (toRademacher ε)))^2)
      ≤ (1/2) * ∫ ε, gradientNormSq (n + 1)
          (fun ε' => f (rademacherSumProd (n + 1) (toRademacher ε'))) ε
          ∂(bernoulliUniform (n + 1)) := hbound
    _ = (1/2) * ∑ i : Fin (n + 1), ∫ x,
          (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
            ∂rademacherProductMeasure (n + 1) := by
        rw [gradient_eq_sum_shifted hf]

/-- For a compactly supported C² test `f`, the entropy of `f²` under the normalized
sum law of `n + 1` independent Rademacher signs is at most half the sum of the
expected squared changes in `f` when each sign is flipped. -/
theorem bernoulli_logSobolev_app {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (n : ℕ) :
    LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2) ≤
    (1/2) * ∑ i : Fin (n + 1), ∫ x,
        (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
          ∂rademacherProductMeasure (n + 1) :=
  bernoulli_logSobolev_continuous hf.continuous n

end BernoulliLSI

end
