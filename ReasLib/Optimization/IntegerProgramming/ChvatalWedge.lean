/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure
public import ReasLib.Optimization.IntegerProgramming.IterationRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A wedge with large Chvátal rank

The two-dimensional wedge with slopes of magnitude `t` has an integer hull
whose second coordinate is at most one. After `j` pure-integer Chvátal rounds,
the iterate still contains the wedge obtained by lowering both right-hand
sides by `j / 2`. For `j < t` its apex lies above the integer-hull bound.
This gives a lower bound of `t` on the rank whenever the rank exists.
-/

public section

namespace ChvatalWedge

open scoped IntegerVectorNotation Matrix

/-- The wedge `P = {x ∈ ℝ² : t x₁ + x₂ ≤ 1 + t, -t x₁ + x₂ ≤ 1}`. -/
@[expose] def polyhedron (t : ℕ) : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ |
    (t : ℝ) * x 0 + x 1 ≤ 1 + t ∧
      -((t : ℝ) * x 0) + x 1 ≤ 1}

/-- Membership in the wedge is equivalent to the two coordinate inequalities
`t x₁ + x₂ ≤ 1 + t` and `-t x₁ + x₂ ≤ 1`. -/
theorem mem_polyhedron_iff
    {t : ℕ} {x : Fin 2 → ℝ} :
    x ∈ polyhedron t ↔
      (t : ℝ) * x 0 + x 1 ≤ 1 + t ∧
        -((t : ℝ) * x 0) + x 1 ≤ 1 :=
  Iff.rfl

/-- The ordered coefficient rows `(t, 1)` and `(-t, 1)` of the wedge. -/
@[expose] def matrix (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(t : ℝ), 1;
    -((t : ℝ)), 1]

/-- At stage `j` the right-hand side lowers both wedge bounds by `j / 2`,
a half-unit per round. -/
@[expose] noncomputable def shiftedRhs (t j : ℕ) : Fin 2 → ℝ :=
  ![1 + t - (j : ℝ) / 2, 1 - (j : ℝ) / 2]

/-- The feasible region obtained by shifting both wedge bounds down by `j / 2`
to track which points survive successive Chvátal closures. -/
@[expose] def shiftedPolyhedron (t j : ℕ) : Set (Fin 2 → ℝ) :=
  primal_feasible_region
    (matrix t)
    (shiftedRhs t j)

/-- Membership in the shifted wedge is equivalent to the two coordinate inequalities
`t x₁ + x₂ ≤ 1 + t - j / 2` and `-t x₁ + x₂ ≤ 1 - j / 2`. -/
theorem mem_shiftedPolyhedron_iff
    {t j : ℕ} {x : Fin 2 → ℝ} :
    x ∈ shiftedPolyhedron t j ↔
      (t : ℝ) * x 0 + x 1 ≤ 1 + t - (j : ℝ) / 2 ∧
        -((t : ℝ) * x 0) + x 1 ≤ 1 - (j : ℝ) / 2 := by
  -- Unfold the two-row matrix description into the two coordinate inequalities.
  rw [shiftedPolyhedron, mem_primal_feasible_region_iff]
  constructor
  · intro hx
    have h0 : (t : ℝ) * x 0 + x 1 ≤ 1 + t - (j : ℝ) / 2 := by
      simpa [matrix, shiftedRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 0
    have h1 : -((t : ℝ) * x 0) + x 1 ≤ 1 - (j : ℝ) / 2 := by
      simpa [matrix, shiftedRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx 1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [matrix, shiftedRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [matrix, shiftedRhs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

/-- The wedge with zero shift is the original wedge. -/
theorem shiftedPolyhedron_zero_eq
    (t : ℕ) :
    shiftedPolyhedron t 0 = polyhedron t := by
  ext x
  -- The `j = 0` shifted system is exactly the two coordinate inequalities.
  rw [mem_shiftedPolyhedron_iff, mem_polyhedron_iff]
  simp

/-- The second coefficient of a row multiplier is the sum of its two coordinates,
since both rows have second coefficient one. -/
private lemma vecMul_second
    {t : ℕ} (u : Fin 2 → ℝ) :
    (u ᵥ* matrix t) 1 = u 0 + u 1 := by
  -- Normalize the second column of the row product.
  simp [matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The first coefficient of a row multiplier is the slope times the difference of
its two coordinates. -/
private lemma vecMul_first
    {t : ℕ} (u : Fin 2 → ℝ) :
    (u ᵥ* matrix t) 0 = (t : ℝ) * u 0 - (t : ℝ) * u 1 := by
  -- Normalize the first column of the row product.
  simp [matrix, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- If both induced coefficients of a row multiplier are integral, its shifted bound
is the half-integer determined by those coefficients, the slope and the stage. -/
private lemma shiftedBound_eq_halfInteger
    (t j : ℕ)
    (u : Fin 2 → ℝ)
    {a0 a1 : ℤ}
    (ha0 : (u ᵥ* matrix t) 0 = (a0 : ℝ))
    (ha1 : (u ᵥ* matrix t) 1 = (a1 : ℝ)) :
    u ⬝ᵥ shiftedRhs t j =
      ((a0 + (Int.ofNat t + 2 - Int.ofNat j) * a1 : ℤ) : ℝ) / 2 := by
  -- Rewrite the doubled bound in terms of the two row-product coefficients.
  have htwo :
      2 * (u ⬝ᵥ shiftedRhs t j) =
        (a0 : ℝ) + (((t : ℝ) + 2 - j) * (a1 : ℝ)) := by
    calc
      2 * (u ⬝ᵥ shiftedRhs t j)
          = 2 * (u 0 * (1 + t - (j : ℝ) / 2) + u 1 * (1 - (j : ℝ) / 2)) := by
              simp [shiftedRhs, dotProduct, Fin.sum_univ_two]
      _ = ((t : ℝ) * u 0 - (t : ℝ) * u 1) +
            (((t : ℝ) + 2 - j) * (u 0 + u 1)) := by ring
      _ = (u ᵥ* matrix t) 0 +
            (((t : ℝ) + 2 - j) * (u ᵥ* matrix t) 1) := by
              rw [vecMul_first, vecMul_second]
      _ = (a0 : ℝ) + (((t : ℝ) + 2 - j) * (a1 : ℝ)) := by rw [ha0, ha1]
  have hcast :
      (((a0 + (Int.ofNat t + 2 - Int.ofNat j) * a1 : ℤ) : ℤ) : ℝ) =
        (a0 : ℝ) + (((t : ℝ) + 2 - j) * (a1 : ℝ)) := by
    norm_num
  linarith

/-- The floor of a real half-integer `(N : ℝ) / 2` is the integer quotient `N / 2`. -/
private lemma halfInteger_floor_eq
    (N : ℤ) :
    ((Int.floor ((N : ℝ) / 2) : ℤ) : ℝ) = ((N / 2 : ℤ) : ℝ) := by
  -- This is exactly `Int.floor_div_natCast` specialized to the real cast of `N`.
  simpa using congrArg (fun z : ℤ ↦ (z : ℝ))
    (Int.floor_div_natCast (N : ℝ) 2)

/-- For a nonnegative row multiplier with integral induced coefficients, the bound
at stage `j + 1` is at most the floor of the bound at stage `j`. -/
private lemma shiftedBound_succ_le_floor
    (t j : ℕ)
    (u : Fin 2 → ℝ)
    (hu_nonneg : ∀ i : Fin 2, 0 ≤ u i)
    {a0 a1 : ℤ}
    (ha0 : (u ᵥ* matrix t) 0 = (a0 : ℝ))
    (ha1 : (u ᵥ* matrix t) 1 = (a1 : ℝ)) :
    u ⬝ᵥ shiftedRhs t (j + 1) ≤
      ((Int.floor (u ⬝ᵥ shiftedRhs t j) : ℤ) : ℝ) := by
  let N : ℤ := a0 + (Int.ofNat t + 2 - Int.ofNat j) * a1
  have hdelta :
      u ⬝ᵥ shiftedRhs t j = (N : ℝ) / 2 := by
    simpa [N] using shiftedBound_eq_halfInteger t j u ha0 ha1
  have ha1_eq_sum : (a1 : ℝ) = u 0 + u 1 := by
    rw [← ha1, vecMul_second]
  by_cases ha1_zero : a1 = 0
  · -- Zero second coefficient forces the whole nonnegative multiplier to vanish.
    have hsum_zero : u 0 + u 1 = 0 := by
      simpa [ha1_zero] using ha1_eq_sum.symm
    have hu0_zero : u 0 = 0 := by
      nlinarith [hu_nonneg 0, hu_nonneg 1, hsum_zero]
    have hu1_zero : u 1 = 0 := by
      nlinarith [hu_nonneg 0, hu_nonneg 1, hsum_zero]
    have hsucc_zero : u ⬝ᵥ shiftedRhs t (j + 1) = 0 := by
      simp [shiftedRhs, dotProduct, Fin.sum_univ_two, hu0_zero, hu1_zero]
    have hzero : u ⬝ᵥ shiftedRhs t j = 0 := by
      simp [shiftedRhs, dotProduct, Fin.sum_univ_two, hu0_zero, hu1_zero]
    rw [hsucc_zero, hzero]
    norm_num
  · have ha1_nonneg : 0 ≤ a1 := by
      have hsum_nonneg : 0 ≤ u 0 + u 1 := by
        nlinarith [hu_nonneg 0, hu_nonneg 1]
      rw [← ha1_eq_sum] at hsum_nonneg
      exact_mod_cast hsum_nonneg
    have ha1_one : 1 ≤ a1 := by
      omega
    have hdelta_succ :
        u ⬝ᵥ shiftedRhs t (j + 1) =
          ((N - a1 : ℤ) : ℝ) / 2 := by
      -- Advancing the shift lowers the multiplier bound by `(u 0 + u 1) / 2 = a1 / 2`.
      calc
        u ⬝ᵥ shiftedRhs t (j + 1)
            = u ⬝ᵥ shiftedRhs t j - (u 0 + u 1) / 2 := by
                simp [shiftedRhs, dotProduct, Fin.sum_univ_two]
                ring
        _ = (N : ℝ) / 2 - (a1 : ℝ) / 2 := by rw [hdelta, ha1_eq_sum]
        _ = (((N - a1 : ℤ) : ℝ) / 2) := by
              norm_num
              ring
    have hdiv_int : N - a1 ≤ 2 * (N / 2) := by
      omega
    have hdiv_real : ((N - a1 : ℤ) : ℝ) ≤ 2 * ((N / 2 : ℤ) : ℝ) := by
      exact_mod_cast hdiv_int
    rw [hdelta_succ, hdelta, halfInteger_floor_eq]
    linarith

/-- The pure-integer Chvátal closure of the stage-`j` wedge contains the
stage-`j + 1` wedge. -/
private lemma shiftedPolyhedron_succ_subset_closure
    (t j : ℕ) :
    shiftedPolyhedron t (j + 1) ⊆
      ChvatalClosure.pureInteger (shiftedPolyhedron t j) := by
  intro x hx
  rw [shiftedPolyhedron]
  apply (ChvatalClosure.mem_pureInteger_matrix_iff
    (matrix t)
    (shiftedRhs t j) x).mpr
  rw [chvatalClosure.mem_iff]
  refine ⟨?_, ?_⟩
  · -- The `(j + 1)`st wedge is visibly contained in the `j`th wedge.
    have hx_pair := mem_shiftedPolyhedron_iff.mp hx
    have hx_prev : x ∈ shiftedPolyhedron t j := by
      rw [mem_shiftedPolyhedron_iff]
      constructor
      · have hshift :
            1 + (t : ℝ) - ((j + 1 : ℕ) : ℝ) / 2 ≤
              1 + (t : ℝ) - (j : ℝ) / 2 := by
            have hsucc :
                (((j + 1 : ℕ) : ℝ) / 2) = (j : ℝ) / 2 + 1 / 2 := by
              norm_num
              ring
            rw [hsucc]
            nlinarith
        exact hx_pair.1.trans hshift
      · have hshift :
            1 - ((j + 1 : ℕ) : ℝ) / 2 ≤
              1 - (j : ℝ) / 2 := by
            have hsucc :
                (((j + 1 : ℕ) : ℝ) / 2) = (j : ℝ) / 2 + 1 / 2 := by
              norm_num
              ring
            rw [hsucc]
            nlinarith
        exact hx_pair.2.trans hshift
    simpa [shiftedPolyhedron] using hx_prev
  · intro u hu
    rcases (isChvatalMultiplier_univ_iff
        (matrix t) u).1 hu with
      ⟨hu_nonneg, hu_int⟩
    obtain ⟨a0, ha0⟩ := hu_int 0
    obtain ⟨a1, ha1⟩ := hu_int 1
    have hx_bound :
        (u ᵥ* matrix t) ⬝ᵥ x ≤
          u ⬝ᵥ shiftedRhs t (j + 1) := by
      -- Validity on the smaller shifted wedge comes from the nonnegative row multiplier itself.
      have hrow :
          (matrix t) *ᵥ x ≤
            shiftedRhs t (j + 1) :=
        (mem_primal_feasible_region_iff (matrix t) (shiftedRhs t (j + 1)) x).mp hx
      calc
        (u ᵥ* matrix t) ⬝ᵥ x =
            u ⬝ᵥ ((matrix t) *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec]
        _ ≤ u ⬝ᵥ shiftedRhs t (j + 1) :=
          dotProduct_le_dotProduct_of_nonneg_left hrow hu_nonneg
    have hhalf_step :
        u ⬝ᵥ shiftedRhs t (j + 1) ≤
          ((Int.floor (u ⬝ᵥ shiftedRhs t j) : ℤ) : ℝ) :=
      shiftedBound_succ_le_floor t j u hu_nonneg ha0 ha1
    exact hx_bound.trans hhalf_step

/-- The wedge with both bounds lowered by `j / 2` survives `j` rounds of
pure-integer Chvátal closure of the original wedge. -/
lemma shiftedPolyhedron_subset_iterate
    (t j : ℕ) :
    shiftedPolyhedron t j ⊆
      (ChvatalClosure.pureInteger^[j]) (polyhedron t) := by
  induction j with
  | zero =>
      -- The base comparison wedge is exactly the original polyhedron.
      simp [shiftedPolyhedron_zero_eq]
  | succ j ih =>
      intro x hx
      -- First move one round using the shifted comparison lemma, then transport along monotonicity.
      have hx_closure :
          x ∈ ChvatalClosure.pureInteger (shiftedPolyhedron t j) :=
        shiftedPolyhedron_succ_subset_closure t j hx
      have hmono :
          ChvatalClosure.pureInteger (shiftedPolyhedron t j) ⊆
            ChvatalClosure.pureInteger
              ((ChvatalClosure.pureInteger^[j]) (polyhedron t)) :=
        ChvatalClosure.pureInteger_mono ih
      simpa [Function.iterate_succ_apply'] using hmono hx_closure

/-- An integer point in the wedge has second coordinate at most one. -/
private lemma second_le_one_of_mem_integerVectors
    {t : ℕ} {x : Fin 2 → ℝ}
    (hx : x ∈ polyhedron t)
    (hx_int : x ∈ ℤ^2) :
    x 1 ≤ 1 := by
  rw [mem_polyhedron_iff] at hx
  rw [mem_integerVectors_iff_forall] at hx_int
  obtain ⟨z, hz⟩ := hx_int 0
  have hz_cases : z ≤ 0 ∨ 1 ≤ z := by
    omega
  -- Split on the integral first coordinate and use the row whose slack becomes nonpositive.
  cases hz_cases with
  | inl hz_nonpos =>
      have hx0_nonpos : x 0 ≤ 0 := by
        rw [← hz]
        exact_mod_cast hz_nonpos
      have htx_nonpos : (t : ℝ) * x 0 ≤ 0 := by
        nlinarith
      linarith [hx.2, htx_nonpos]
  | inr hz_one =>
      have hx0_one : 1 ≤ x 0 := by
        rw [← hz]
        exact_mod_cast hz_one
      have htx_ge_t : (t : ℝ) ≤ (t : ℝ) * x 0 := by
        nlinarith
      linarith [hx.1, htx_ge_t]

/-- The integer hull of the wedge lies in the halfspace `x₂ ≤ 1`. -/
private lemma integerHull_subset_second_le_one
    (t : ℕ) :
    IntegerHull.hull (polyhedron t) ⊆ {x : Fin 2 → ℝ | x 1 ≤ 1} := by
  rw [IntegerHull.hull_eq_convexHull]
  refine convexHull_min ?_ ?_
  · intro x hx
    exact second_le_one_of_mem_integerVectors hx.1 hx.2
  · -- The coordinate halfspace is convex because the second coordinate is affine.
    intro x hx y hy a b ha hb hab
    dsimp at hx hy ⊢
    have hcomb : a * x 1 + b * y 1 ≤ 1 := by
      nlinarith
    simpa [Pi.smul_apply, Pi.add_apply] using hcomb

/-- If the wedge of slope `t` has pure-integer Chvátal rank `k`, then `t ≤ k`. -/
theorem le_chvatalRank
    {t k : ℕ}
    (hk : IterationRank.IsPolyhedronRank
      ChvatalClosure.pureInteger (polyhedron t) k) :
    t ≤ k := by
  by_contra htk
  have hlt : k < t := Nat.not_le.mp htk
  let w : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 + ((t - k : ℝ) / 2)]
  have hw_shifted : w ∈ shiftedPolyhedron t k := by
    -- The midpoint witness lies on both boundary lines of the `k`th shifted wedge.
    rw [mem_shiftedPolyhedron_iff]
    constructor
    · simp [w]
      ring_nf
      linarith
    · simp [w]
      ring_nf
      linarith
  have hw_iter :
      w ∈ (ChvatalClosure.pureInteger^[k]) (polyhedron t) :=
    shiftedPolyhedron_subset_iterate t k hw_shifted
  have hw_second_gt_one : 1 < w 1 := by
    -- The branch `k < t` makes the witness strictly above the integer-hull halfspace.
    have hkt_real : (k : ℝ) < (t : ℝ) := by
      exact_mod_cast hlt
    simp [w]
    linarith
  have hw_not_hull : w ∉ IntegerHull.hull (polyhedron t) := by
    intro hw_hull
    have hw_second_le_one :
        w 1 ≤ 1 :=
      integerHull_subset_second_le_one t hw_hull
    linarith
  have hw_hull : w ∈ IntegerHull.hull (polyhedron t) := by
    simpa [hk.eq_integer_hull] using hw_iter
  exact hw_not_hull hw_hull

/-- If the wedge of slope `t` has a pure-integer Chvátal rank, every iterate
of its pure-integer Chvátal closure with index `j < t` differs from the integer hull. -/
theorem iterate_ne_integerHull_of_lt
    {t k j : ℕ}
    (hk : IterationRank.IsPolyhedronRank
      ChvatalClosure.pureInteger (polyhedron t) k)
    (hj : j < t) :
    (ChvatalClosure.pureInteger^[j]) (polyhedron t) ≠
      IntegerHull.hull (polyhedron t) := by
  exact hk.not_eq_integer_hull <| lt_of_lt_of_le hj (le_chvatalRank hk)

end ChvatalWedge
