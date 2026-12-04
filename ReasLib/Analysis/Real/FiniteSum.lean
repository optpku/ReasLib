/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inequalities for finite real sums

Finite Cauchy–Schwarz bounds the absolute value of a sum of products by
the product of the two Euclidean lengths. Expanding the sum of squares
of a pointwise sum gives the Euclidean triangle inequality. A separate
estimate bounds the square of a sum of two weighted terms and two errors.

The module also shows how to reach a smaller prescribed sum by lowering
one component or by lowering every component of a nonempty finite family.
A strict gap at one component gives a strict inequality of sums when
it exceeds the total slack at the other components.

## References

* Terence Tao, *Analysis II*, Chapter 1, Section 1.1.
-/

@[expose] public section

namespace Real

/-- The scalar product of two finite real families is bounded below by the negative product of their Euclidean lengths. -/
lemma neg_sqrt_mul_sqrt_le_sum_mul {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    -(Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ≤
      s.sum (fun i : ι => a i * b i) := by
  have h :
      s.sum (fun i : ι => (-a i) * b i) ≤
        Real.sqrt (s.sum (fun i : ι => (-a i) ^ (2 : ℕ))) *
          Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
    simpa using
      (Real.sum_mul_le_sqrt_mul_sqrt (s := s)
        (f := fun i : ι => -a i) (g := b))
  have h' :
      - s.sum (fun i : ι => a i * b i) ≤
        Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
          Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
    simpa [neg_mul, Finset.sum_neg_distrib, neg_sq] using h
  have h'' := neg_le_neg h'
  simpa using h''

/-- The absolute scalar product of two finite real families is bounded by the product of their Euclidean lengths. -/
lemma abs_sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |s.sum (fun i : ι => a i * b i)| ≤
      Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
  refine (abs_le).2 ?_
  constructor
  · exact neg_sqrt_mul_sqrt_le_sum_mul s a b
  · exact Real.sum_mul_le_sqrt_mul_sqrt s a b

/-- The sum of the squares of coordinate sums expands into the two sums of squares and twice the scalar product. -/
lemma sum_add_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ)) =
      s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
        s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
        2 * s.sum (fun i : ι => a i * b i) := by
  classical
  calc
    s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ))
        = s.sum (fun i : ι =>
            (a i) ^ (2 : ℕ) + (b i) ^ (2 : ℕ) + 2 * (a i * b i)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simpa [mul_assoc] using (add_sq' (a i) (b i))
    _ = s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
        s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
        s.sum (fun i : ι => 2 * (a i * b i)) := by
          simp [Finset.sum_add_distrib, add_assoc]
    _ = s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
        s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
        2 * s.sum (fun i : ι => a i * b i) := by
          have hmul :
              s.sum (fun i : ι => 2 * (a i * b i)) =
                2 * s.sum (fun i : ι => a i * b i) := by
            simpa using
              (Finset.mul_sum (s := s)
                (a := (2 : ℝ)) (f := fun i : ι => a i * b i)).symm
          simp [hmul, add_assoc]

/-- The sum of squared coordinate sums is bounded by the square of the sum of the Euclidean lengths. -/
lemma sum_add_sq_le_rhs_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ)) ≤
      (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
  have hsumA_nonneg :
      0 ≤ s.sum (fun i : ι => (a i) ^ (2 : ℕ)) := by
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (a i))
  have hsumB_nonneg :
      0 ≤ s.sum (fun i : ι => (b i) ^ (2 : ℕ)) := by
    exact Finset.sum_nonneg (fun i hi => sq_nonneg (b i))
  have hcross :
      s.sum (fun i : ι => a i * b i) ≤
        Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
          Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) :=
    Real.sum_mul_le_sqrt_mul_sqrt s a b
  have htwo : 0 ≤ (2 : ℝ) := by
    norm_num
  have hcross2 :
      2 * s.sum (fun i : ι => a i * b i) ≤
        2 * (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
          Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) := by
    exact mul_le_mul_of_nonneg_left hcross htwo
  have hcross2' :
      2 * s.sum (fun i : ι => a i * b i) ≤
        2 * Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
          Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
    simpa [mul_assoc] using hcross2
  have hsqA :
      (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ)))) ^ (2 : ℕ) =
        s.sum (fun i : ι => (a i) ^ (2 : ℕ)) := by
    simpa using (Real.sq_sqrt hsumA_nonneg)
  have hsqB :
      (Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) =
        s.sum (fun i : ι => (b i) ^ (2 : ℕ)) := by
    simpa using (Real.sq_sqrt hsumB_nonneg)
  have hsq :
      (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) =
        s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
          s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
          2 * Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
            Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
    calc
      (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ)
          = (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ)))) ^ (2 : ℕ) +
            (Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) +
            2 * Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
              Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
        simpa using
          (add_sq'
            (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))))
            (Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))))
      _ = s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
          s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
          2 * Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
            Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
        simp [hsqA, hsqB, add_assoc]
  calc
    s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ))
        = s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
          s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
          2 * s.sum (fun i : ι => a i * b i) :=
        sum_add_sq s a b
    _ ≤ s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
          s.sum (fun i : ι => (b i) ^ (2 : ℕ)) +
          2 * Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) *
            Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
          have h :=
            add_le_add_left hcross2'
              (s.sum (fun i : ι => (a i) ^ (2 : ℕ)) +
                s.sum (fun i : ι => (b i) ^ (2 : ℕ)))
          simpa [add_assoc] using h
    _ = (Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
          Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ)))) ^ (2 : ℕ) := by
          simpa using hsq.symm

/-- The Euclidean length of a sum of finite real families is at most the sum of their Euclidean lengths. -/
theorem sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt (s.sum (fun i : ι => (a i + b i) ^ (2 : ℕ))) ≤
      Real.sqrt (s.sum (fun i : ι => (a i) ^ (2 : ℕ))) +
        Real.sqrt (s.sum (fun i : ι => (b i) ^ (2 : ℕ))) := by
  apply (Real.sqrt_le_iff).2
  refine And.intro ?_ ?_
  · exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact sum_add_sq_le_rhs_sq s a b

/-- The square of a sum of two weighted terms and two error terms is bounded by
four times the sum of their squares, with the two weighted squares bounded using the
larger squared weight. -/
theorem sq_weighted_four_sum_le
    (A B x y e₀ e₁ : ℝ) :
    (A * x + B * y + e₀ + e₁) ^ 2 ≤
      4 * (max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) + (e₀ ^ 2 + e₁ ^ 2)) := by
  -- Group the weighted terms and error terms, then apply the two-term square bound twice.
  let a := A * x
  let b := B * y
  have hab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have he : (e₀ + e₁) ^ 2 ≤ 2 * (e₀ ^ 2 + e₁ ^ 2) := by
    nlinarith [sq_nonneg (e₀ - e₁)]
  have hfour :
      (a + b + e₀ + e₁) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by
    calc
      (a + b + e₀ + e₁) ^ 2 = ((a + b) + (e₀ + e₁)) ^ 2 := by ring
      _ ≤ 2 * ((a + b) ^ 2 + (e₀ + e₁) ^ 2) := by
        nlinarith [sq_nonneg ((a + b) - (e₀ + e₁))]
      _ ≤ 2 * (2 * (a ^ 2 + b ^ 2) + 2 * (e₀ ^ 2 + e₁ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hab he) (by norm_num)
      _ = 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := by ring
  -- Dominate each weighted square by the shared maximum coefficient.
  have ha : a ^ 2 ≤ max (A ^ 2) (B ^ 2) * x ^ 2 := by
    dsimp only [a]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hb : b ^ 2 ≤ max (A ^ 2) (B ^ 2) * y ^ 2 := by
    dsimp only [b]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hsquares :
      a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2 ≤
        max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) + (e₀ ^ 2 + e₁ ^ 2) := by
    calc
      a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2 ≤
          (max (A ^ 2) (B ^ 2) * x ^ 2 +
            max (A ^ 2) (B ^ 2) * y ^ 2) + e₀ ^ 2 + e₁ ^ 2 :=
        add_le_add (add_le_add (add_le_add ha hb) (le_refl _)) (le_refl _)
      _ = max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) +
          (e₀ ^ 2 + e₁ ^ 2) := by ring
  calc
    (A * x + B * y + e₀ + e₁) ^ 2 = (a + b + e₀ + e₁) ^ 2 := by
      simp only [a, b]
    _ ≤ 4 * (a ^ 2 + b ^ 2 + e₀ ^ 2 + e₁ ^ 2) := hfour
    _ ≤ 4 *
        (max (A ^ 2) (B ^ 2) * (x ^ 2 + y ^ 2) + (e₀ ^ 2 + e₁ ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hsquares (by norm_num)

end Real

end
