/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ReasLib.Analysis.SpecialFunctions.ChebyshevGauss

/-!
# The normalized discrete cosine matrix

The columns of `Matrix.normalizedCosine` sample cosine modes at the
Chebyshev–Gauss angles. The constant column has normalization `1 / √n`,
and the positive-frequency columns have normalization `√(2 / n)`.
Discrete cosine orthogonality gives an identity Gram matrix and hence
membership in the real orthogonal group.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

open scoped BigOperators Matrix

namespace Matrix

/-- The explicit real cosine matrix with first column `1 / √n` and remaining columns
`√(2 / n) * cos (((2 * i + 1) * j * π) / (2 * n))` in zero-based `Fin n` coordinates. -/
@[expose] noncomputable def normalizedCosine (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if j.1 = 0 then
      1 / Real.sqrt n
    else
      Real.sqrt ((2 : ℝ) / n) *
        Real.cos (((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n))

/-- The entrywise formula for `normalizedCosine`. -/
theorem normalizedCosine_apply (n : ℕ) (i j : Fin n) :
    normalizedCosine n i j =
      if j.1 = 0 then
        1 / Real.sqrt n
      else
        Real.sqrt ((2 : ℝ) / n) *
          Real.cos (((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)) := by
  rfl

/-- For nonzero `n`, the entry angle factors as the mode index times the odd
Chebyshev–Gauss angle of the sample. -/
private lemma normalizedCosine_angle_eq (n : ℕ) (hn : n ≠ 0) (i j : Fin n) :
    (((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)) =
      (j : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)) := by
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [hnR]

/-- For nonzero `n`, each entry of the column Gram matrix of the normalized
DCT-II basis equals the corresponding identity entry. -/
lemma normalizedCosine_transpose_mul_self_apply (n : ℕ) (hn : n ≠ 0) (j k : Fin n) :
    ((normalizedCosine n)ᵀ * normalizedCosine n) j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  have hsqrt : Real.sqrt n ≠ 0 := by
    exact Real.sqrt_ne_zero'.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  by_cases hj0 : j.1 = 0
  · by_cases hk0 : k.1 = 0
    · have hjk : j = k := Fin.ext (hj0.trans hk0.symm)
      -- The first column is constant, so its norm is the normalized cardinality sum.
      calc
        ((normalizedCosine n)ᵀ * normalizedCosine n) j k =
            ∑ i : Fin n, (1 / Real.sqrt n) * (1 / Real.sqrt n) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, normalizedCosine_apply, hj0, hk0]
        _ = (n : ℝ) * ((1 / Real.sqrt n) * (1 / Real.sqrt n)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
          have hsq : (Real.sqrt n) ^ 2 = n := by
            rw [sq, Real.mul_self_sqrt]
            positivity
          field_simp [hsqrt]
          simp [hsq]
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
          rw [Matrix.one_apply]
          simp [hjk]
    · -- The first column is orthogonal to every nonzero cosine mode.
      have hjk : j ≠ k := by
        intro h
        exact hk0 (h ▸ hj0)
      have hsum :
          ∑ i : Fin n, Real.cos ((k : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) = 0 := by
        simpa [hj0, hk0, hjk] using Real.sum_cos_mul_cos_gauss n hn j k
      have hangle :
          (∑ i : Fin n, Real.cos ((((2 * (i : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n)))) =
            ∑ i : Fin n, Real.cos ((k : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [normalizedCosine_angle_eq n hn i k]
      calc
        ((normalizedCosine n)ᵀ * normalizedCosine n) j k =
            ∑ i : Fin n,
              (1 / Real.sqrt n) *
                (Real.sqrt ((2 : ℝ) / n) *
                  Real.cos ((((2 * (i : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n)))) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, normalizedCosine_apply, hj0, hk0]
        _ = (1 / Real.sqrt n) *
              ∑ i : Fin n,
                Real.sqrt ((2 : ℝ) / n) *
                  Real.cos ((((2 * (i : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n))) := by
          rw [Finset.mul_sum]
        _ = (1 / Real.sqrt n) *
              (Real.sqrt ((2 : ℝ) / n) *
                ∑ i : Fin n, Real.cos ((((2 * (i : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n)))) := by
          congr 1
          rw [Finset.mul_sum]
        _ = ((1 / Real.sqrt n) * Real.sqrt ((2 : ℝ) / n)) *
              ∑ i : Fin n, Real.cos ((k : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) := by
          rw [hangle]
          ring
        _ = 0 := by
          rw [hsum]
          ring
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
          rw [Matrix.one_apply]
          simp [hjk]
  · by_cases hk0 : k.1 = 0
    · -- Symmetry gives the mixed zero/nonzero column case.
      have hjk : j ≠ k := by
        intro h
        exact hj0 (h ▸ hk0)
      have hsum :
          ∑ i : Fin n, Real.cos ((j : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) = 0 := by
        simpa [hj0, hk0, hjk] using Real.sum_cos_mul_cos_gauss n hn j k
      have hangle :
          (∑ i : Fin n, Real.cos ((((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)))) =
            ∑ i : Fin n, Real.cos ((j : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [normalizedCosine_angle_eq n hn i j]
      calc
        ((normalizedCosine n)ᵀ * normalizedCosine n) j k =
            ∑ i : Fin n,
              (Real.sqrt ((2 : ℝ) / n) *
                  Real.cos ((((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)))) *
                (1 / Real.sqrt n) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, normalizedCosine_apply, hj0, hk0]
        _ = (∑ i : Fin n,
              Real.sqrt ((2 : ℝ) / n) *
                Real.cos ((((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)))) *
              (1 / Real.sqrt n) := by
          rw [Finset.sum_mul]
        _ = (Real.sqrt ((2 : ℝ) / n) *
              ∑ i : Fin n, Real.cos ((((2 * (i : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)))) *
              (1 / Real.sqrt n) := by
          congr 1
          rw [Finset.mul_sum]
        _ = (Real.sqrt ((2 : ℝ) / n) *
              ∑ i : Fin n, Real.cos ((j : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi)))) *
              (1 / Real.sqrt n) := by
          rw [hangle]
        _ = 0 := by
          rw [hsum]
          ring
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
          rw [Matrix.one_apply]
          simp [hjk]
    · -- The nonzero columns reduce to the discrete cosine orthogonality helper.
      have hsum :
          ∑ i : Fin n,
            Real.cos ((j : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) *
              Real.cos ((k : ℝ) * ((((2 * (i : ℝ) + 1) / (2 * n)) * Real.pi))) =
            if j = k then (n : ℝ) / 2 else 0 := by
        simpa [hj0, hk0] using Real.sum_cos_mul_cos_gauss n hn j k
      have hangle :
          (∑ x : Fin n,
              Real.cos ((((2 * (x : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n))) *
                Real.cos ((((2 * (x : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n))) =
            ∑ x : Fin n,
              Real.cos ((j : ℝ) * ((((2 * (x : ℝ) + 1) / (2 * n)) * Real.pi))) *
                Real.cos ((k : ℝ) * ((((2 * (x : ℝ) + 1) / (2 * n)) * Real.pi)))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [normalizedCosine_angle_eq n hn x j, normalizedCosine_angle_eq n hn x k]
      calc
        ((normalizedCosine n)ᵀ * normalizedCosine n) j k =
            ∑ x : Fin n,
              (Real.sqrt ((2 : ℝ) / n) *
                  Real.cos ((((2 * (x : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n)))) *
                (Real.sqrt ((2 : ℝ) / n) *
                  Real.cos ((((2 * (x : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n)))) := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, normalizedCosine_apply, hj0, hk0]
        _ = ∑ x : Fin n,
              (Real.sqrt ((2 : ℝ) / n) * Real.sqrt ((2 : ℝ) / n)) *
                (Real.cos ((((2 * (x : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n))) *
                  Real.cos ((((2 * (x : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n)))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        _ = (Real.sqrt ((2 : ℝ) / n) * Real.sqrt ((2 : ℝ) / n)) *
              ∑ x : Fin n,
                Real.cos ((((2 * (x : ℝ) + 1) * (j : ℝ) * Real.pi) / (2 * n))) *
                  Real.cos ((((2 * (x : ℝ) + 1) * (k : ℝ) * Real.pi) / (2 * n))) := by
          rw [Finset.mul_sum]
        _ = (Real.sqrt ((2 : ℝ) / n) * Real.sqrt ((2 : ℝ) / n)) *
              ∑ x : Fin n,
                Real.cos ((j : ℝ) * ((((2 * (x : ℝ) + 1) / (2 * n)) * Real.pi))) *
                  Real.cos ((k : ℝ) * ((((2 * (x : ℝ) + 1) / (2 * n)) * Real.pi))) := by
          rw [hangle]
        _ = (Real.sqrt ((2 : ℝ) / n) * Real.sqrt ((2 : ℝ) / n)) *
              (if j = k then (n : ℝ) / 2 else 0) := by
          rw [hsum]
        _ = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
          have hnonneg : 0 ≤ (2 : ℝ) / n := by
            positivity
          rw [Real.mul_self_sqrt hnonneg]
          by_cases hjk : j = k
          · have : (2 / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by
              field_simp [hnR]
            rw [ite_eq_left hjk, this]
            rw [Matrix.one_apply]
            simp [hjk]
          · rw [ite_eq_right hjk]
            rw [Matrix.one_apply]
            simp [hjk]

/-- The normalized real DCT-II basis belongs to the orthogonal group in every
dimension, including dimension zero. -/
theorem normalizedCosine_mem_orthogonalGroup (n : ℕ) :
    normalizedCosine n ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  -- Check orthogonality entrywise through the transpose-times-self identity.
  rw [Matrix.mem_orthogonalGroup_iff']
  by_cases hn : n = 0
  · subst hn
    ext j k
    exact Fin.elim0 j
  · ext j k
    exact normalizedCosine_transpose_mul_self_apply n hn j k

end Matrix
