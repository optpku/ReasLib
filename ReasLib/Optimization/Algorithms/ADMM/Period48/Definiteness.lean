/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.Period48.PivotCertificate
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Positive definiteness of the period-48 Gram matrix

The positive leading principal minors of `2K - I₉₆` give a factorization
`L D Lᵀ` with unit lower triangular `L` and a positive diagonal `D`.
The entries of the factors come from ratios of bordered and leading principal
minors. Reindexing the resulting positive definite matrix and adding the
positive semidefinite update `3hhᵀ` proves that the Gram matrix is positive
definite.
-/

@[expose] public section

namespace ConsensusADMM.Period48
namespace FractionFree

-- The `LDLᵀ` certificate behind the definiteness of `2K - I₉₆`.
--
-- The elimination stages are leading bordered minors (`stage_eq_borderedMinor`), so the
-- definiteness of `2K - I₉₆` can be read off from the sequence of leading principal
-- minors rather than from the integer elimination itself (whose pivots have up to 771
-- bits).  The lemmas below build the resulting `ldlL * diagonal ldlD * ldlLᵀ`
-- factorization purely algebraically: the multiplier `ldlL i k` is the bordered minor of
-- the rows `{0, …, k - 1, i}` and the columns `{0, …, k - 1, k}` divided by the `k`-th
-- leading principal minor, and the diagonal entry `ldlD k` is the quotient of consecutive
-- leading principal minors.  The residual identity `ldlResidual_eq` shows by induction on
-- `m` that after `m` outer-product terms the remainder is the level-`m` bordered minor
-- divided by the preceding leading principal minor, its successor step being Dodgson's
-- condensation identity `borderedMinor_dodgson`.  The factorization `j0_map_eq_ldl` then
-- follows by stopping the expansion at `min i j`.

/-- The leading principal minor of `2K - I₉₆` through coordinate `k`, which is also the
`k`-th pivot of the fraction-free elimination, as a real number. -/
def beta (k : Fin 96) : ℝ := (borderedMinor k k k : ℝ)

/-- Every leading principal minor of `2K - I₉₆` is strictly positive. -/
lemma beta_pos (k : Fin 96) : 0 < beta k := by
  rw [beta, borderedMinor_self]
  exact_mod_cast principal_det_pos k

/-- Every leading principal minor of `2K - I₉₆` is nonzero. -/
lemma beta_ne_zero (k : Fin 96) : beta k ≠ 0 := ne_of_gt (beta_pos k)

/-- The leading principal minor at the first coordinate is the entry `(0, 0)` of
`2K - I₉₆`. -/
lemma beta_zero :
    beta (⟨0, by omega⟩ : Fin 96) =
      (j0 (⟨0, by omega⟩ : Fin 96) (⟨0, by omega⟩ : Fin 96) : ℝ) := by
  rw [beta]
  exact congrArg (fun z : ℤ ↦ (z : ℝ))
    (borderedMinor_zero (⟨0, by omega⟩ : Fin 96) (⟨0, by omega⟩ : Fin 96))

/-- The real level-zero bordered minor is the corresponding entry of `2K - I₉₆`. -/
lemma borderedMinor_zero_cast (x y : Fin 96) :
    (borderedMinor (⟨0, by omega⟩ : Fin 96) x y : ℝ) = (j0 x y : ℝ) :=
  congrArg (fun z : ℤ ↦ (z : ℝ)) (borderedMinor_zero x y)

/-- The unit lower-triangular factor of the `LDLᵀ` decomposition of `2K - I₉₆`: its
`(i, k)` entry is the bordered minor of the rows `{0, …, k - 1, i}` and the columns
`{0, …, k - 1, k}` divided by the `k`-th leading principal minor, and is zero above the
diagonal. -/
noncomputable def ldlL : Matrix (Fin 96) (Fin 96) ℝ :=
  fun i k ↦ if k ≤ i then (borderedMinor k i k : ℝ) / beta k else 0

/-- The diagonal factor of the `LDLᵀ` decomposition of `2K - I₉₆`: the quotient of
consecutive leading principal minors, with denominator `1` at the first coordinate. -/
noncomputable def ldlD (k : Fin 96) : ℝ :=
  beta k / (if k.val = 0 then 1 else beta ⟨k.val - 1, by omega⟩)

/-- Every entry of the diagonal factor of the `LDLᵀ` decomposition is strictly positive. -/
lemma ldlD_pos (k : Fin 96) : 0 < ldlD k := by
  rw [ldlD]
  by_cases h : k.val = 0
  · rw [ite_eq_left h, div_one]
    exact beta_pos k
  · rw [ite_eq_right h]
    exact div_pos (beta_pos k) (beta_pos _)

/-- The unit lower-triangular factor of the `LDLᵀ` decomposition has unit diagonal. -/
lemma ldlL_self (k : Fin 96) : ldlL k k = 1 := by
  rw [ldlL, ite_eq_left le_rfl]
  exact div_self (beta_ne_zero k)

/-- The unit lower-triangular factor of the `LDLᵀ` decomposition vanishes strictly above
the diagonal. -/
lemma ldlL_eq_zero_of_lt (i k : Fin 96) (h : i < k) : ldlL i k = 0 := by
  rw [ldlL, ite_eq_right (not_le.mpr h)]

/-- The sum of the first `m` outer-product terms of the `LDLᵀ` decomposition of
`2K - I₉₆`. -/
noncomputable def ldlPartialSum (m : ℕ) (i j : Fin 96) : ℝ :=
  ∑ k : Fin 96, if k.val < m then ldlL i k * ldlD k * ldlL j k else 0

/-- The residual of the `LDLᵀ` decomposition of `2K - I₉₆` after `m` terms: the difference
between the entry of the matrix and the first `m` outer-product terms. -/
noncomputable def ldlResidual (m : ℕ) (i j : Fin 96) : ℝ :=
  (j0 i j : ℝ) - ldlPartialSum m i j

/-- Passing from `m` to `m + 1` terms of the `LDLᵀ` decomposition adds the single
outer-product term indexed by `⟨m⟩`. -/
lemma ldlPartialSum_succ (m : ℕ) (hm : m < 96) (i j : Fin 96) :
    ldlPartialSum (m + 1) i j =
      ldlPartialSum m i j + ldlL i ⟨m, hm⟩ * ldlD ⟨m, hm⟩ * ldlL j ⟨m, hm⟩ := by
  have hsplit : ldlPartialSum (m + 1) i j =
      ldlPartialSum m i j +
        ∑ k : Fin 96, if k = (⟨m, hm⟩ : Fin 96) then
          ldlL i k * ldlD k * ldlL j k else 0 := by
    rw [ldlPartialSum, ldlPartialSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy k.val m with h | h | h
    · have hk : ¬ k = (⟨m, hm⟩ : Fin 96) :=
        fun hkm ↦ (by omega : k.val ≠ m) (by rw [hkm])
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right hk]
      ring
    · rw [ite_eq_left (by omega), ite_eq_right (by omega : ¬ k.val < m), ite_eq_left (Fin.ext h)]
      ring
    · have hk : ¬ k = (⟨m, hm⟩ : Fin 96) :=
        fun hkm ↦ (by omega : k.val ≠ m) (by rw [hkm])
      rw [ite_eq_right (by omega : ¬ k.val < m + 1), ite_eq_right (by omega : ¬ k.val < m), ite_eq_right hk]
      ring
  rw [hsplit, Finset.sum_ite_eq' Finset.univ]
  simp

/-- The residual of the `LDLᵀ` decomposition after `m + 1` terms is the residual after `m`
terms with the `⟨m⟩`-th outer-product term removed. -/
lemma ldlResidual_succ (m : ℕ) (hm : m < 96) (i j : Fin 96) :
    ldlResidual (m + 1) i j =
      ldlResidual m i j - ldlL i ⟨m, hm⟩ * ldlD ⟨m, hm⟩ * ldlL j ⟨m, hm⟩ := by
  rw [ldlResidual, ldlResidual, ldlPartialSum_succ m hm i j]
  ring

/-- The residual of the `LDLᵀ` decomposition before any term is removed is the entry of
`2K - I₉₆` itself. -/
lemma ldlResidual_zero (i j : Fin 96) : ldlResidual 0 i j = (j0 i j : ℝ) := by
  rw [ldlResidual, ldlPartialSum]
  simp

/-- The difference of two real fractions with nonzero denominators `p` and `q * p`
written over the common denominator `p * q`. -/
private lemma div_sub_mul_div_eq (a b c p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    a / p - b * c / (q * p) = (a * q - b * c) / (p * q) := by
  field_simp

/-- The difference between a real number and the product `(x / c) * c * (y / c)`
written over the nonzero denominator `c`. -/
private lemma sub_div_mul_mul_div (a x y c : ℝ) (hc : c ≠ 0) :
    a - x / c * c * (y / c) = (c * a - y * x) / c := by
  field_simp

/-- A real fraction whose numerator is a product that factors through `p`. -/
private lemma mul_div_mul_div_eq_div (A b c p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (h : A * p = b * c) : b * c / (p * q) = A / q := by
  rw [← h]
  field_simp

/-- The residual of the `LDLᵀ` decomposition of `2K - I₉₆` after `m` terms is the bordered
minor at level `m` divided by the preceding leading principal minor. -/
lemma ldlResidual_eq (m : ℕ) :
    ∀ (hm : m < 96) (i j : Fin 96), m ≤ i.val → m ≤ j.val →
      ldlResidual m i j = (borderedMinor ⟨m, hm⟩ i j : ℝ) /
        (if m = 0 then 1 else beta ⟨m - 1, by omega⟩) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm i j hi hj
    rcases m with _ | _ | k
    · -- Level zero: the residual is the entry of `2K - I₉₆` itself.
      have hz : (0 : ℕ) = 0 := rfl
      rw [ldlResidual_zero, ite_eq_left hz, div_one]
      exact (congrArg (fun z : ℤ ↦ (z : ℝ)) (borderedMinor_zero i j)).symm
    · -- Level one: the divisor is the first pivot and the removed term carries the
      -- leading `2 × 2` minor, so the residual is a single fraction identity.
      have hstep := ldlResidual_succ 0 (by omega) i j
      have hz1 : ¬ (0 + 1 : ℕ) = 0 := by omega
      have hidx0 : (⟨0 + 1 - 1, by omega⟩ : Fin 96) = (⟨0, by omega⟩ : Fin 96) :=
        Fin.ext (by show 0 + 1 - 1 = 0; omega)
      rw [hstep, ldlResidual_zero, ite_eq_right hz1, hidx0]
      have hL : ∀ x : Fin 96, ldlL x (⟨0, by omega⟩ : Fin 96) =
          (j0 x (⟨0, by omega⟩ : Fin 96) : ℝ) /
            (j0 (⟨0, by omega⟩ : Fin 96) (⟨0, by omega⟩ : Fin 96) : ℝ) := by
        intro x
        have h0x : (⟨0, by omega⟩ : Fin 96) ≤ x := Nat.zero_le _
        rw [ldlL, ite_eq_left h0x, beta, borderedMinor_zero_cast, borderedMinor_zero_cast]
      have hD : ldlD (⟨0, by omega⟩ : Fin 96) =
          (j0 (⟨0, by omega⟩ : Fin 96) (⟨0, by omega⟩ : Fin 96) : ℝ) := by
        have hz : (⟨0, by omega⟩ : Fin 96).val = 0 := rfl
        rw [ldlD, ite_eq_left hz, div_one, beta_zero]
      have h00 : (j0 (⟨0, by omega⟩ : Fin 96) (⟨0, by omega⟩ : Fin 96) : ℝ) ≠ 0 := by
        have h := beta_pos (⟨0, by omega⟩ : Fin 96)
        rw [beta_zero] at h
        exact ne_of_gt h
      have hbm : (borderedMinor (⟨0 + 1, hm⟩ : Fin 96) i j : ℝ) =
          (j0 (⟨0, by omega⟩ : Fin 96) (⟨0, by omega⟩ : Fin 96) : ℝ) * (j0 i j : ℝ) -
            (j0 (⟨0, by omega⟩ : Fin 96) j : ℝ) * (j0 i (⟨0, by omega⟩ : Fin 96) : ℝ) := by
        have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (borderedMinor_one i j)
        push_cast at h
        exact h
      have hsym : (j0 j (⟨0, by omega⟩ : Fin 96) : ℝ) =
          (j0 (⟨0, by omega⟩ : Fin 96) j : ℝ) :=
        congrArg (fun z : ℤ ↦ (z : ℝ))
          (Matrix.IsSymm.apply j0_isSymm (⟨0, by omega⟩ : Fin 96) j)
      rw [hL i, hL j, hD, hsym, hbm, beta_zero]
      exact sub_div_mul_mul_div _ _ _ _ h00
    · -- Level `k + 2`: the induction hypothesis at level `k + 1` describes the residual,
      -- and Desnanot–Jacobi at level `k + 1` evaluates the single removed term.
      have hk1 : k + 1 < 96 := by omega
      have hstep := ldlResidual_succ (k + 1) hk1 i j
      have hne : ¬ (k + 1 + 1 : ℕ) = 0 := by omega
      have hzero : ¬ (k + 1 : ℕ) = 0 := by omega
      have hidxk : (⟨k + 1 - 1, by omega⟩ : Fin 96) = (⟨k, by omega⟩ : Fin 96) :=
        Fin.ext (by show k + 1 - 1 = k; omega)
      have ihraw := ih (k + 1) (by omega) hk1 i j (by omega) (by omega)
      rw [ite_eq_right hzero, hidxk] at ihraw
      have hidx2 : (⟨k + 1 + 1 - 1, by omega⟩ : Fin 96) = (⟨k + 1, hk1⟩ : Fin 96) :=
        Fin.ext (by show k + 1 + 1 - 1 = k + 1; omega)
      rw [hstep, ihraw, hidx2, ite_eq_right hne]
      have hL : ∀ x : Fin 96, k + 1 ≤ x.val → ldlL x (⟨k + 1, hk1⟩ : Fin 96) =
          (borderedMinor ⟨k + 1, hk1⟩ x ⟨k + 1, hk1⟩ : ℝ) / beta ⟨k + 1, hk1⟩ := by
        intro x hx
        have hle : (⟨k + 1, hk1⟩ : Fin 96) ≤ x := by
          show k + 1 ≤ x.val
          exact hx
        rw [ldlL, ite_eq_left hle]
      have hD : ldlD (⟨k + 1, hk1⟩ : Fin 96) = beta ⟨k + 1, hk1⟩ / beta ⟨k, by omega⟩ := by
        have hne0 : ¬ (⟨k + 1, hk1⟩ : Fin 96).val = 0 := by show ¬ k + 1 = 0; omega
        have hidx : (⟨k + 1 - 1, by omega⟩ : Fin 96) = (⟨k, by omega⟩ : Fin 96) :=
          Fin.ext (by show k + 1 - 1 = k; omega)
        rw [ldlD, ite_eq_right hne0, hidx]
      rw [hL i (by omega), hL j (by omega), hD]
      -- Desnanot–Jacobi expresses the removed term through the next bordered minor.
      have hA : (borderedMinor ⟨k + 1, hk1⟩ i j : ℝ) * beta ⟨k + 1, hk1⟩ -
            (borderedMinor ⟨k + 1, hk1⟩ i ⟨k + 1, hk1⟩ : ℝ) *
              (borderedMinor ⟨k + 1, hk1⟩ j ⟨k + 1, hk1⟩ : ℝ) =
          (borderedMinor ⟨k + 2, hm⟩ i j : ℝ) * beta ⟨k, by omega⟩ := by
        have hdod := borderedMinor_dodgson (k + 1) (by omega) (by omega) i j
          (by omega) (by omega)
        rw [borderedMinor_comm (⟨k + 1, by omega⟩ : Fin 96) (⟨k + 1, by omega⟩ : Fin 96) j]
          at hdod
        have hcast := congrArg (fun z : ℤ ↦ (z : ℝ)) hdod.symm
        push_cast at hcast
        have h1 : (borderedMinor ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 1, by omega⟩ : ℝ) *
              (borderedMinor ⟨k + 1, by omega⟩ i j : ℝ) =
            (borderedMinor ⟨k + 1, hk1⟩ i j : ℝ) * beta ⟨k + 1, hk1⟩ := by
          rw [beta]
          ring
        have h2 : (borderedMinor ⟨k, by omega⟩ ⟨k, by omega⟩ ⟨k, by omega⟩ : ℝ) =
            beta ⟨k, by omega⟩ := by
          rw [beta]
        rw [h1, h2] at hcast
        exact hcast
      have hp : beta ⟨k, by omega⟩ ≠ 0 := beta_ne_zero _
      have hq : beta ⟨k + 1, hk1⟩ ≠ 0 := beta_ne_zero _
      -- Combine the three factors of the removed term into a single fraction.
      have hmul : ((borderedMinor ⟨k + 1, hk1⟩ i ⟨k + 1, hk1⟩ : ℝ) / beta ⟨k + 1, hk1⟩) *
            (beta ⟨k + 1, hk1⟩ / beta ⟨k, by omega⟩) *
            ((borderedMinor ⟨k + 1, hk1⟩ j ⟨k + 1, hk1⟩ : ℝ) / beta ⟨k + 1, hk1⟩) =
          (borderedMinor ⟨k + 1, hk1⟩ i ⟨k + 1, hk1⟩ : ℝ) *
              (borderedMinor ⟨k + 1, hk1⟩ j ⟨k + 1, hk1⟩ : ℝ) /
            (beta ⟨k + 1, hk1⟩ * beta ⟨k, by omega⟩) := by
        field_simp
      rw [hmul, div_sub_mul_div_eq _ _ _ _ _ hp hq, hA,
        mul_comm ((borderedMinor ⟨k + 2, hm⟩ i j : ℝ)) (beta ⟨k, by omega⟩)]
      rw [mul_div_mul_left _ _ hp]

/-- If `A * p = B * C` and `p` and `q` are nonzero, then the fraction `A / q`
factors as `(B / p) * (p / q) * (C / p)`. -/
private lemma div_eq_div_mul_mul (A B C p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (h : A * p = B * C) :
    A / q = B / p * (p / q) * (C / p) := by
  field_simp
  linarith [h]

/-- At its last coordinate the residual of the `LDLᵀ` decomposition equals the single
outer-product term removed there. -/
lemma ldlResidual_eq_last (m : ℕ) (hm : m < 96) (i j : Fin 96)
    (hi : m ≤ i.val) (hj : m ≤ j.val) (hmin : m = i.val ∨ m = j.val) :
    ldlResidual m i j = ldlL i ⟨m, hm⟩ * ldlD ⟨m, hm⟩ * ldlL j ⟨m, hm⟩ := by
  have hres := ldlResidual_eq m hm i j hi hj
  have hL : ∀ x : Fin 96, m ≤ x.val → ldlL x (⟨m, hm⟩ : Fin 96) =
      (borderedMinor ⟨m, hm⟩ x ⟨m, hm⟩ : ℝ) / beta ⟨m, hm⟩ := by
    intro x hx
    have hle : (⟨m, hm⟩ : Fin 96) ≤ x := by
      show m ≤ x.val
      exact hx
    rw [ldlL, ite_eq_left hle]
  have hD : ldlD (⟨m, hm⟩ : Fin 96) =
      beta ⟨m, hm⟩ / (if m = 0 then 1 else beta ⟨m - 1, by omega⟩) := rfl
  rw [hres, hL i hi, hL j hj, hD]
  have hbne : beta ⟨m, hm⟩ ≠ 0 := beta_ne_zero _
  have hDne : (if m = 0 then 1 else beta ⟨m - 1, by omega⟩) ≠ 0 := by
    by_cases h : m = 0
    · rw [ite_eq_left h]
      exact one_ne_zero
    · rw [ite_eq_right h]
      exact beta_ne_zero _
  have hnum : (borderedMinor ⟨m, hm⟩ i j : ℝ) * beta ⟨m, hm⟩ =
      (borderedMinor ⟨m, hm⟩ i ⟨m, hm⟩ : ℝ) *
        (borderedMinor ⟨m, hm⟩ j ⟨m, hm⟩ : ℝ) := by
    have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (borderedMinor_mul_self m hm i j hmin)
    push_cast at h
    rw [beta]
    exact h
  exact div_eq_div_mul_mul _ _ _ _ _ hbne hDne hnum

/-- Past the last coordinate of the decomposition the removed terms vanish, because one of
the two multipliers of such a term is zero. -/
lemma ldlPartialSum_eq_self (m : ℕ) (hm : m ≤ 96) (i j : Fin 96)
    (h : ∀ k : Fin 96, m ≤ k.val → ldlL i k * ldlD k * ldlL j k = 0) :
    ldlPartialSum 96 i j = ldlPartialSum m i j := by
  rw [ldlPartialSum, ldlPartialSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.val < m
  · rw [ite_eq_left (lt_of_lt_of_le hk hm), ite_eq_left hk]
  · rw [ite_eq_left k.isLt, ite_eq_right hk, h k (not_lt.mp hk)]

/-- The `LDLᵀ` factorization of the real matrix `2K - I₉₆` underlying the definiteness
certificate. -/
lemma j0_map_eq_ldl :
    j0.map (Int.castRingHom ℝ) = ldlL * Matrix.diagonal ldlD * ldlL.transpose := by
  ext i j
  rw [Matrix.map_apply]
  -- The decomposition is exact as soon as its residual vanishes, which happens right after
  -- the `min i.val j.val`-th term.
  have hm0 : min i.val j.val < 96 := lt_of_le_of_lt (min_le_left _ _) i.isLt
  have hle_i : min i.val j.val ≤ i.val := min_le_left _ _
  have hle_j : min i.val j.val ≤ j.val := min_le_right _ _
  have hmin : min i.val j.val = i.val ∨ min i.val j.val = j.val := by
    rcases le_total i.val j.val with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  -- Unfold the residual identity at the last coordinate and remove the final term.
  have hzero : ldlResidual (min i.val j.val + 1) i j = 0 := by
    rw [ldlResidual_succ _ hm0, ldlResidual_eq_last _ hm0 i j hle_i hle_j hmin]
    ring
  have hsum : ldlPartialSum 96 i j = ldlPartialSum (min i.val j.val + 1) i j := by
    refine ldlPartialSum_eq_self (min i.val j.val + 1) (by omega) i j fun k hk ↦ ?_
    have hgt : min i.val j.val < k.val := by omega
    rcases le_total i.val j.val with h | h
    · have hik : i < k := by show i.val < k.val; omega
      rw [ldlL_eq_zero_of_lt i k hik, zero_mul, zero_mul]
    · have hjk : j < k := by show j.val < k.val; omega
      rw [ldlL_eq_zero_of_lt j k hjk, mul_zero]
  have hres96 : ldlResidual 96 i j = 0 := by
    rw [ldlResidual, hsum, ← ldlResidual]
    exact hzero
  have hj0 : ldlPartialSum 96 i j = (j0 i j : ℝ) := by
    have h := hres96
    rw [ldlResidual] at h
    linarith
  -- The sum is the `(i, j)` entry of the matrix product `L * diagonal d * Lᵀ`.
  have hinner : ∀ k : Fin 96,
      (∑ l : Fin 96, ldlL i l * (if l = k then ldlD l else 0)) = ldlL i k * ldlD k := by
    intro k
    have hpt : ∀ l : Fin 96, ldlL i l * (if l = k then ldlD l else 0) =
        (if l = k then ldlL i l * ldlD l else 0) := by
      intro l
      by_cases h : l = k
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl (fun l _ ↦ hpt l), Finset.sum_ite_eq' Finset.univ]
    simp
  have hmat : (ldlL * Matrix.diagonal ldlD * ldlL.transpose) i j = ldlPartialSum 96 i j := by
    rw [ldlPartialSum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    rw [hinner k, ite_eq_left k.isLt]
  -- The two spellings of the integer-to-real cast (`Int.castRingHom ℝ` from `Matrix.map`
  -- and the coercion in the residual) are definitionally equal, so the final comparison is
  -- closed by the residual identity rather than by `rw`.
  rw [hmat]
  exact hj0.symm

end FractionFree

/-- The real matrix obtained from the integer matrix `2K - I₉₆` is positive definite. -/
theorem j0_posDef : (j0.map (Int.castRingHom ℝ)).PosDef := by
  -- Replace the matrix by its `LDLᵀ` factorization, which is exact by `j0_map_eq_ldl`.
  rw [FractionFree.j0_map_eq_ldl]
  -- The multiplier vanishes strictly above the diagonal and has unit diagonal, so it is
  -- lower triangular with determinant the product of its diagonal entries, namely `1`.
  have htri : FractionFree.ldlL.BlockTriangular OrderDual.toDual := by
    intro i k hik
    exact FractionFree.ldlL_eq_zero_of_lt i k hik
  have hdet : FractionFree.ldlL.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    simp [FractionFree.ldlL_self]
  -- Consequently the multiplier is invertible, so conjugating by it does not change the
  -- definiteness of the quadratic form.
  have hU : IsUnit FractionFree.ldlL := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  -- The diagonal factor is positive definite because every leading principal minor of
  -- `2K - I₉₆` is strictly positive (`ldlD_pos`).
  have hpos : (Matrix.diagonal FractionFree.ldlD).PosDef :=
    Matrix.PosDef.diagonal fun k ↦ FractionFree.ldlD_pos k
  -- Over `ℝ` the conjugate transpose is the transpose, so the invertible-conjugation
  -- criterion transfers positive definiteness from the diagonal factor to `2K - I₉₆`.
  have hstar : star FractionFree.ldlL = FractionFree.ldlL.transpose := by
    ext i j
    simp
  have key : (FractionFree.ldlL * Matrix.diagonal FractionFree.ldlD *
      star FractionFree.ldlL).PosDef :=
    (Matrix.IsUnit.posDef_star_right_conjugate_iff
      (x := Matrix.diagonal FractionFree.ldlD) hU).mpr hpos
  rw [hstar] at key
  exact key

/-- Reindexing the flat integer matrix `2K - I₉₆` along `finProdFinEquiv` and adding
the rank-one correction `3hhᵀ` reproduces the period-48 Gram matrix `H`. -/
lemma gramMatrix_eq_j0_reindex_add_rankOne :
    gramMatrix =
      (j0.map (Int.castRingHom ℝ)).submatrix finProdFinEquiv finProdFinEquiv +
        (3 : ℝ) • Matrix.vecMulVec perturbationVector perturbationVector := by
  -- Compare entries block by block: `j0_blocks` gives the reindexed integer part and
  -- the defining body of `gramMatrix` gives the rank-one perturbation.
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, gramMatrix_apply, j0_blocks, Int.coe_castRingHom]
  push_cast
  ring

/-- The period-48 Gram matrix `H = 2K - I₉₆ + 3hhᵀ` is positive definite. -/
theorem gramMatrix_posDef : gramMatrix.PosDef := by
  -- Rewrite `H` as a reindexing of the positive definite `2K - I₉₆` plus a positive
  -- semidefinite rank-one term, then apply the two definiteness closure rules.
  rw [gramMatrix_eq_j0_reindex_add_rankOne]
  refine (j0_posDef.submatrix finProdFinEquiv.injective).add_posSemidef ?_
  refine Matrix.PosSemidef.smul ?_ (by norm_num : (0 : ℝ) ≤ 3)
  simpa using Matrix.posSemidef_vecMulVec_star_self perturbationVector

end ConsensusADMM.Period48
