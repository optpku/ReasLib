/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Polynomial bounds relative to a nonnegative weight -/

public section

namespace ENNReal

variable {ι : Type*} {w : ι → ℝ} {a f g : ι → ℝ≥0∞}

/-- A polynomial bound in a parameter relative to a prescribed weight.
Both zero and infinite weights are allowed, so no division by the weight is needed. -/
def HasPolynomialBound (w : ι → ℝ) (a f : ι → ℝ≥0∞) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ i, f i ≤ ENNReal.ofReal (C * w i ^ n) * a i

namespace HasPolynomialBound

theorem of_uniform {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, f i ≤ ENNReal.ofReal C * a i) :
    HasPolynomialBound w a f :=
  ⟨C, 0, hC, by simpa only [pow_zero, mul_one] using h⟩

theorem of_le (h : ∀ i, f i ≤ a i) : HasPolynomialBound w a f :=
  of_uniform zero_le_one fun i => by simpa only [ofReal_one, one_mul] using h i

theorem uniform (h : HasPolynomialBound (fun _ => 1) a f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i ≤ ENNReal.ofReal C * a i := by
  obtain ⟨C, n, hC, h⟩ := h
  exact ⟨C, hC, by simpa only [one_pow, mul_one] using h⟩

theorem mono (hf : HasPolynomialBound w a f) (h : ∀ i, g i ≤ f i) :
    HasPolynomialBound w a g := by
  obtain ⟨C, n, hC, hC'⟩ := hf
  exact ⟨C, n, hC, fun i => (h i).trans (hC' i)⟩

theorem mono_envelope {b : ι → ℝ≥0∞} (hf : HasPolynomialBound w a f)
    (h : ∀ i, a i ≤ b i) : HasPolynomialBound w b f := by
  obtain ⟨C, n, hC, h'⟩ := hf
  exact ⟨C, n, hC, fun i => (h' i).trans (mul_le_mul_right (h i) _)⟩

/-- Carry a varying factor through a bound without dividing by it. -/
theorem scale {b : ι → ℝ≥0∞} (hf : HasPolynomialBound w a f)
    (s : ι → ℝ≥0∞) (h : ∀ i, s i * a i ≤ b i) :
    HasPolynomialBound w b (fun i => s i * f i) := by
  obtain ⟨C, n, hC, h'⟩ := hf
  refine ⟨C, n, hC, fun i => (mul_le_mul_right (h' i) _).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_right (h i) _

theorem const_mul (hf : HasPolynomialBound w a f) {B : ℝ} (hB : 0 ≤ B) :
    HasPolynomialBound w a (fun i => ENNReal.ofReal B * f i) := by
  obtain ⟨C, n, hC, hC'⟩ := hf
  refine ⟨B * C, n, mul_nonneg hB hC, fun i => ?_⟩
  rw [mul_assoc B, ofReal_mul hB, mul_assoc]
  exact mul_le_mul_right (hC' i) _

/-- Substitute a polynomial bound for the envelope. -/
theorem trans (hg : HasPolynomialBound w f g) (hf : HasPolynomialBound w a f)
    (hw : ∀ i, 0 ≤ w i) : HasPolynomialBound w a g := by
  obtain ⟨C, n, hC, h⟩ := hg
  obtain ⟨D, m, hD, h'⟩ := hf
  refine ⟨C * D, n + m, mul_nonneg hC hD, fun i => (h i).trans ?_⟩
  rw [pow_add, mul_mul_mul_comm C D, ofReal_mul (mul_nonneg hC (pow_nonneg (hw i) _)), mul_assoc]
  exact mul_le_mul_right (h' i) _

/-- One more factor of the parameter increases the degree by one. -/
theorem mul_weight (hf : HasPolynomialBound w a f) (hw : ∀ i, 0 ≤ w i) :
    HasPolynomialBound w a (fun i => ENNReal.ofReal (w i) * f i) := by
  refine HasPolynomialBound.trans ⟨1, 1, zero_le_one, fun i => ?_⟩ hf hw
  rw [pow_one, one_mul]

/-- A uniform bound relative to the envelope multiplied by a fixed power.
This version lets a calculation retain an explicit degree throughout. -/
theorem uniform_pow_iff (n : ℕ) :
    HasPolynomialBound (fun _ => 1) (fun i => ENNReal.ofReal (w i ^ n) * a i) f ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, f i ≤ ENNReal.ofReal (C * w i ^ n) * a i := by
  constructor
  · intro h
    obtain ⟨C, hC, h⟩ := h.uniform
    exact ⟨C, hC, by simpa only [ofReal_mul hC, mul_assoc] using h⟩
  · rintro ⟨C, hC, h⟩
    exact of_uniform hC (by simpa only [ofReal_mul hC, mul_assoc] using h)

/-- Put an estimate of degree at most n into a common envelope of degree n. -/
theorem of_pow_le {C : ℝ} {n m : ℕ} (hC : 0 ≤ C) (hw : ∀ i, 1 ≤ w i)
    (hm : m ≤ n) (h : ∀ i, f i ≤ ENNReal.ofReal (C * w i ^ m) * a i) :
    HasPolynomialBound (fun _ => 1) (fun i => ENNReal.ofReal (w i ^ n) * a i) f := by
  apply (uniform_pow_iff n).mpr
  exact ⟨C, hC, fun i => (h i).trans (mul_le_mul_left (ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw i) hm) hC)) _)⟩

theorem add (hf : HasPolynomialBound w a f) (hg : HasPolynomialBound w a g)
    (hw : ∀ i, 1 ≤ w i) : HasPolynomialBound w a (fun i => f i + g i) := by
  obtain ⟨C, m, hC, hf⟩ := hf
  obtain ⟨D, n, hD, hg⟩ := hg
  refine ⟨C + D, max m n, add_nonneg hC hD, fun i => ?_⟩
  have hw' := pow_nonneg (zero_le_one.trans (hw i)) (max m n)
  rw [add_mul, ofReal_add (mul_nonneg hC hw') (mul_nonneg hD hw'), add_mul]
  exact add_le_add
    ((hf i).trans (mul_le_mul_left (ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw i) (le_max_left _ _)) hC)) _))
    ((hg i).trans (mul_le_mul_left (ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hw i) (le_max_right _ _)) hD)) _))

theorem sum {κ : Type*} (s : Finset κ) {u : κ → ι → ℝ≥0∞}
    (hu : ∀ k ∈ s, HasPolynomialBound w a (u k)) (hw : ∀ i, 1 ≤ w i) :
    HasPolynomialBound w a (fun i => ∑ k ∈ s, u k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_le fun i => by simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hu k (Finset.mem_insert_self _ _)).add
      (ih fun l hl => hu l (Finset.mem_insert_of_mem hl)) hw

/-- Take the same constant for finitely many estimates, retaining their
dependence on the index through the common envelope. -/
theorem uniform_finite {κ : Type*} [Fintype κ] {u : κ → ι → ℝ≥0∞}
    (hu : ∀ k, HasPolynomialBound (fun _ => 1) a (u k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i k, u k i ≤ ENNReal.ofReal C * a i := by
  obtain ⟨C, hC, h⟩ := (sum Finset.univ (fun k _ => hu k) (fun _ => le_rfl)).uniform
  exact ⟨C, hC, fun i k => (Finset.single_le_sum (f := fun l => u l i)
    (fun _ _ => zero_le) (Finset.mem_univ k)).trans (h i)⟩

end HasPolynomialBound

end ENNReal
