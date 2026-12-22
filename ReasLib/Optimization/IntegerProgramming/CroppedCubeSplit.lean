/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CroppedCube
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterated split closures of the cropped cube

If a convex set contains the layer of cube points with exactly `j` half-integral
coordinates and all other coordinates binary, its pure-integer split closure contains
the next layer. Consequently, after `k < n` rounds the split closure of the
`n`-dimensional cropped cube still contains the layer with `k + 1` half-integral
coordinates. In positive dimension the cube center survives `n - 1` rounds.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.4.1.
-/

open scoped BigOperators SplitHullNotation

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming

/-- The `k`-fold pure-integer split closure of the cropped cube. -/
def croppedCubeSplitIterate (n k : ℕ) : Set (Fin n → ℝ) :=
  (split_closure^[k]) (croppedCube n)

/-- The zeroth split iterate is the cropped cube itself. -/
theorem croppedCubeSplitIterate_zero
    (n : ℕ) :
    croppedCubeSplitIterate n 0 = croppedCube n :=
  rfl

/-- The successor split iterate is the pure-integer split closure of the previous iterate. -/
theorem croppedCubeSplitIterate_succ
    (n k : ℕ) :
    croppedCubeSplitIterate n (k + 1) =
      (croppedCubeSplitIterate n k)^split := by
  simp [croppedCubeSplitIterate, Function.iterate_succ_apply']

/-- Every split iterate of the cropped cube is convex. Each successor iterate is an
intersection of convex hulls of split branches. -/
private theorem convex_croppedCubeSplitIterate
    (n k : ℕ) :
    Convex ℝ (croppedCubeSplitIterate n k) := by
  induction k with
  | zero =>
      simpa [croppedCubeSplitIterate_zero] using convex_croppedCube n
  | succ k ih =>
      -- The successor iterate is an intersection of split hulls of the previous iterate.
      rw [croppedCubeSplitIterate_succ, split_closure]
      refine convex_iInter₂ ?_
      intro π π0
      simpa [split_hull] using
        (convex_convexHull ℝ
          (split_branch_lower (croppedCubeSplitIterate n k) π.1 π0 ∪
            split_branch_upper (croppedCubeSplitIterate n k) π.1 π0))

/-- the split value of a fractional-layer point is always a half-integer.
-/
private lemma split_dot_eq_int_half_of_mem_halfIntegralLayer
    {n j : ℕ}
    {π : Fin n → ℤ}
    {x : Fin n → ℝ}
    (hx : x ∈ halfIntegralLayer n j) :
    ∃ z : ℤ, Int.realDotProduct π x = (z : ℝ) / 2 := by
  rw [mem_halfIntegralLayer_iff] at hx
  let coeff : Fin n → ℤ :=
    fun i ↦ if x i = (1 / 2 : ℝ) then π i else if x i = 1 then 2 * π i else 0
  refine ⟨∑ i : Fin n, coeff i, ?_⟩
  -- Each coordinate contributes either `0`, `π i / 2`, or `π i`.
  rw [Int.realDotProduct_eq_sum]
  calc
    ∑ i : Fin n, (π i : ℝ) * x i = ∑ i : Fin n, ((coeff i : ℝ) / 2) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hhalf : x i = (1 / 2 : ℝ)
      · have hcoeff : ((coeff i : ℤ) : ℝ) = (π i : ℝ) := by
          simp [coeff, hhalf]
        calc
          (π i : ℝ) * x i = (π i : ℝ) * (1 / 2 : ℝ) := by rw [hhalf]
          _ = ((coeff i : ℝ) / 2) := by
                rw [hcoeff]
                ring
      · rcases hx.2 i with hhalf' | hzero | hone
        · exact (hhalf hhalf').elim
        · have hcoeff : ((coeff i : ℤ) : ℝ) = 0 := by
            simp [coeff, hzero]
          calc
            (π i : ℝ) * x i = 0 := by rw [hzero]; ring
            _ = ((coeff i : ℝ) / 2) := by
                  rw [hcoeff]
                  ring
        · have hcoeff : ((coeff i : ℤ) : ℝ) = 2 * (π i : ℝ) := by
            simp [coeff, hone]
          calc
            (π i : ℝ) * x i = (π i : ℝ) := by rw [hone]; ring
            _ = ((coeff i : ℝ) / 2) := by
                  rw [hcoeff]
                  ring
    _ = (∑ i : Fin n, (coeff i : ℝ)) / 2 := by
      rw [Finset.sum_div]
    _ = ((∑ i : Fin n, coeff i : ℤ) : ℝ) / 2 := by
      simp

/-- a strip point in a fractional layer has the exact split value
`π0 + 1 / 2`. -/
private lemma split_dot_eq_threshold_add_half_of_mem_strip
    {n j : ℕ}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x : Fin n → ℝ}
    (hx : x ∈ halfIntegralLayer n j)
    (hxStrip : x ∈ split_strip π π0) :
    Int.realDotProduct π x = (π0 : ℝ) + (1 / 2 : ℝ) := by
  rcases split_dot_eq_int_half_of_mem_halfIntegralLayer (π := π) hx with ⟨z, hz⟩
  rw [mem_split_strip_iff] at hxStrip
  -- Multiplying the strip inequalities by `2` pins down the unique odd integer in the strip.
  have hzLowerReal : (((2 * π0 : ℤ) : ℝ)) < (z : ℝ) := by
    rw [hz] at hxStrip
    have hmul :
        (2 : ℝ) * (π0 : ℝ) < (2 : ℝ) * ((z : ℝ) / 2) :=
      mul_lt_mul_of_pos_left hxStrip.1 (by norm_num)
    simpa [two_mul] using hmul
  have hzUpperReal : (z : ℝ) < (((2 * π0 + 2 : ℤ) : ℝ)) := by
    rw [hz] at hxStrip
    have hmul :
        (2 : ℝ) * ((z : ℝ) / 2) < (2 : ℝ) * ((π0 : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hxStrip.2 (by norm_num)
    calc
      (z : ℝ) = (2 : ℝ) * ((z : ℝ) / 2) := by ring
      _ < (2 : ℝ) * ((π0 : ℝ) + 1) := hmul
      _ = (((2 * π0 + 2 : ℤ) : ℝ)) := by
            norm_num
            ring
  have hzLower : 2 * π0 < z := by
    exact_mod_cast hzLowerReal
  have hzUpper : z < 2 * π0 + 2 := by
    exact_mod_cast hzUpperReal
  have hzEq : z = 2 * π0 + 1 := by
    omega
  calc
    Int.realDotProduct π x = (z : ℝ) / 2 := hz
    _ = (((2 * π0 + 1 : ℤ) : ℝ) / 2) := by rw [hzEq]
    _ = (π0 : ℝ) + (1 / 2 : ℝ) := by
          calc
            (((2 * π0 + 1 : ℤ) : ℝ) / 2)
                = ((((2 * π0 : ℤ) : ℝ) + 1) / 2) := by
                    norm_num
            _ = ((((2 * π0 : ℤ) : ℝ) / 2)) + (1 / 2 : ℝ) := by
                  ring
            _ = (π0 : ℝ) + (1 / 2 : ℝ) := by
                  norm_num

/-- if every half-coordinate has zero split coefficient, then the split
value is integral. -/
private lemma split_dot_eq_int_of_half_coeff_zero
    {n j : ℕ}
    {π : Fin n → ℤ}
    {x : Fin n → ℝ}
    (hx : x ∈ halfIntegralLayer n j)
    (hhalfZero : ∀ i : Fin n, x i = (1 / 2 : ℝ) → π i = 0) :
    ∃ z : ℤ, Int.realDotProduct π x = z := by
  rw [mem_halfIntegralLayer_iff] at hx
  let coeff : Fin n → ℤ := fun i ↦ if x i = 1 then π i else 0
  refine ⟨∑ i : Fin n, coeff i, ?_⟩
  -- Once the half-contributions vanish, only the `1`-coordinates remain in the sum.
  rw [Int.realDotProduct_eq_sum]
  calc
    ∑ i : Fin n, (π i : ℝ) * x i = ∑ i : Fin n, (coeff i : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hhalf : x i = (1 / 2 : ℝ)
      · have hpi0 : π i = 0 := hhalfZero i hhalf
        have hcoeff : ((coeff i : ℤ) : ℝ) = 0 := by
          simp [coeff, hhalf]
        calc
          (π i : ℝ) * x i = 0 := by rw [hhalf, hpi0]; norm_num
          _ = (coeff i : ℝ) := by rw [hcoeff]
      · rcases hx.2 i with hhalf' | hzero | hone
        · exact (hhalf hhalf').elim
        · have hcoeff : ((coeff i : ℤ) : ℝ) = 0 := by
            simp [coeff, hzero]
          calc
            (π i : ℝ) * x i = 0 := by rw [hzero]; ring
            _ = (coeff i : ℝ) := by rw [hcoeff]
        · have hcoeff : ((coeff i : ℤ) : ℝ) = (π i : ℝ) := by
            simp [coeff, hone]
          calc
            (π i : ℝ) * x i = (π i : ℝ) := by rw [hone]; ring
            _ = (coeff i : ℝ) := by rw [hcoeff]
    _ = ((∑ i : Fin n, coeff i : ℤ) : ℝ) := by
      simp

/-- the normalized strip value forces some half-coordinate to have a
nonzero split coefficient. -/
private lemma exists_half_coordinate_nonzero_of_split_dot_eq_add_half
    {n j : ℕ}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x : Fin n → ℝ}
    (hx : x ∈ halfIntegralLayer n (j + 1))
    (hsplit : Int.realDotProduct π x = (π0 : ℝ) + (1 / 2 : ℝ)) :
    ∃ i : Fin n, x i = (1 / 2 : ℝ) ∧ π i ≠ 0 := by
  by_contra hnone
  have hhalfZero : ∀ i : Fin n, x i = (1 / 2 : ℝ) → π i = 0 := by
    intro i hi
    by_contra hpi
    exact hnone ⟨i, hi, hpi⟩
  rcases split_dot_eq_int_of_half_coeff_zero (π := π) hx hhalfZero with ⟨z, hz⟩
  have hzEq : (z : ℝ) = (π0 : ℝ) + (1 / 2 : ℝ) := by
    simpa [hz] using hsplit
  have hzParityReal : (((2 * z : ℤ) : ℝ)) = (((2 * π0 + 1 : ℤ) : ℝ)) := by
    calc
      (((2 * z : ℤ) : ℝ)) = 2 * (z : ℝ) := by norm_num
      _ = 2 * ((π0 : ℝ) + (1 / 2 : ℝ)) := by rw [hzEq]
      _ = (((2 * π0 + 1 : ℤ) : ℝ)) := by
            norm_num
            ring
  have hzParity : 2 * z = 2 * π0 + 1 := by
    exact_mod_cast hzParityReal
  omega

/-- changing a half-coordinate to `0` or `1` shifts the split value by
`∓ π_j / 2`. -/
private lemma split_dot_rounding_updates
    {n : ℕ}
    {π : Fin n → ℤ}
    {x : Fin n → ℝ}
    {j : Fin n}
    (hj : x j = (1 / 2 : ℝ)) :
    Int.realDotProduct π (Function.update x j 0) = Int.realDotProduct π x - (π j : ℝ) / 2 ∧
      Int.realDotProduct π (Function.update x j 1) = Int.realDotProduct π x + (π j : ℝ) / 2 := by
  -- Isolate the `j`th summand once and reuse it for both updates.
  rw [Int.realDotProduct_eq_sum, Int.realDotProduct_eq_sum, Int.realDotProduct_eq_sum]
  have hxSum :
      ∑ k : Fin n, (π k : ℝ) * x k =
        (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) * x j := by
    exact
      (Finset.sum_erase_add (Finset.univ) (fun k : Fin n ↦ (π k : ℝ) * x k)
        (Finset.mem_univ j)).symm
  have hzeroSum :
      ∑ k : Fin n, (π k : ℝ) * Function.update x j 0 k =
        (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) := by
    calc
      ∑ k : Fin n, (π k : ℝ) * Function.update x j 0 k
          = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * Function.update x j 0 k) +
              (π j : ℝ) * Function.update x j 0 j := by
                exact
                  (Finset.sum_erase_add (Finset.univ)
                    (fun k : Fin n ↦ (π k : ℝ) * Function.update x j 0 k)
                    (Finset.mem_univ j)).symm
      _ = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) * 0 := by
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro k hk
              have hkne : k ≠ j := (Finset.mem_erase.mp hk).1
              simp [Function.update_of_ne hkne]
            · simp [Function.update]
      _ = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) := by
            ring
  have honeSum :
      ∑ k : Fin n, (π k : ℝ) * Function.update x j 1 k =
        (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) := by
    calc
      ∑ k : Fin n, (π k : ℝ) * Function.update x j 1 k
          = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * Function.update x j 1 k) +
              (π j : ℝ) * Function.update x j 1 j := by
                exact
                  (Finset.sum_erase_add (Finset.univ)
                    (fun k : Fin n ↦ (π k : ℝ) * Function.update x j 1 k)
                    (Finset.mem_univ j)).symm
      _ = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) * 1 := by
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro k hk
              have hkne : k ≠ j := (Finset.mem_erase.mp hk).1
              simp [Function.update_of_ne hkne]
            · simp [Function.update]
      _ = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) := by
            ring
  constructor
  · calc
      ∑ k : Fin n, (π k : ℝ) * Function.update x j 0 k
          = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) := hzeroSum
      _ = ((Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) * x j) -
            (π j : ℝ) / 2 := by
              rw [hj]
              ring
      _ = ∑ k : Fin n, (π k : ℝ) * x k - (π j : ℝ) / 2 := by
            rw [← hxSum]
  · calc
      ∑ k : Fin n, (π k : ℝ) * Function.update x j 1 k
          = (Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) := honeSum
      _ = ((Finset.univ.erase j).sum (fun k ↦ (π k : ℝ) * x k) + (π j : ℝ) * x j) +
            (π j : ℝ) / 2 := by
              rw [hj]
              ring
      _ = ∑ k : Fin n, (π k : ℝ) * x k + (π j : ℝ) / 2 := by
            rw [← hxSum]

/-- a strip point in `F_{j+1}` lies in the split hull of any ambient
set containing `F_j`. -/
private lemma mem_split_hull_of_halfIntegralLayer_mem_strip
    {n j : ℕ}
    {Q : Set (Fin n → ℝ)}
    {π : Fin n → ℤ}
    {π0 : ℤ}
    {x : Fin n → ℝ}
    (hQ : halfIntegralLayer n j ⊆ Q)
    (hx : x ∈ halfIntegralLayer n (j + 1))
    (hxStrip : x ∈ split_strip π π0) :
    x ∈ Q^(π, π0) := by
  have hsplit :
      Int.realDotProduct π x = (π0 : ℝ) + (1 / 2 : ℝ) :=
    split_dot_eq_threshold_add_half_of_mem_strip (π := π) hx hxStrip
  rcases exists_half_coordinate_nonzero_of_split_dot_eq_add_half
      (π := π) (π0 := π0) hx hsplit with ⟨i, hi, hpi_ne_zero⟩
  obtain ⟨hx0Layer, hx1Layer, hmid_eq⟩ := halfIntegralLayer_rounding hx hi
  have hx0Q : Function.update x i 0 ∈ Q := hQ hx0Layer
  have hx1Q : Function.update x i 1 ∈ Q := hQ hx1Layer
  have hupdate :=
    split_dot_rounding_updates (π := π) hi
  -- The sign of `π i` determines which updated point lands in which split branch.
  have hmid :
      midpoint ℝ (Function.update x i 0) (Function.update x i 1) ∈
        convexHull ℝ (split_branch_lower Q π π0 ∪ split_branch_upper Q π π0) := by
    have hsign : 1 ≤ π i ∨ π i ≤ -1 := by
      omega
    rcases hsign with hpos | hneg
    · have hx0Lower : Function.update x i 0 ∈ split_branch_lower Q π π0 := by
        rw [mem_split_branch_lower_iff]
        refine ⟨hx0Q, ?_⟩
        have hpiReal : (1 : ℝ) ≤ (π i : ℝ) := by
          exact_mod_cast hpos
        have hpiHalf : (1 / 2 : ℝ) ≤ (π i : ℝ) / 2 := by
          nlinarith
        calc
          Int.realDotProduct π (Function.update x i 0)
              = (π0 : ℝ) + (1 / 2 : ℝ) - (π i : ℝ) / 2 := by
                  rw [hupdate.1, hsplit]
          _ ≤ (π0 : ℝ) := by
                nlinarith
      have hx1Upper : Function.update x i 1 ∈ split_branch_upper Q π π0 := by
        rw [mem_split_branch_upper_iff]
        refine ⟨hx1Q, ?_⟩
        have hpiReal : (1 : ℝ) ≤ (π i : ℝ) := by
          exact_mod_cast hpos
        have hpiHalf : (1 / 2 : ℝ) ≤ (π i : ℝ) / 2 := by
          nlinarith
        calc
          (π0 : ℝ) + 1
              = (π0 : ℝ) + (1 / 2 : ℝ) + (1 / 2 : ℝ) := by ring
          _ ≤ (π0 : ℝ) + (1 / 2 : ℝ) + (π i : ℝ) / 2 := by
                gcongr
          _ = Int.realDotProduct π (Function.update x i 1) := by
                rw [hupdate.2, hsplit]
      have hx0Hull :
          Function.update x i 0 ∈
            convexHull ℝ (split_branch_lower Q π π0 ∪ split_branch_upper Q π π0) := by
        exact subset_convexHull ℝ _ (Or.inl hx0Lower)
      have hx1Hull :
          Function.update x i 1 ∈
            convexHull ℝ (split_branch_lower Q π π0 ∪ split_branch_upper Q π π0) := by
        exact subset_convexHull ℝ _ (Or.inr hx1Upper)
      exact (convex_convexHull ℝ _).midpoint_mem hx0Hull hx1Hull
    · have hx0Upper : Function.update x i 0 ∈ split_branch_upper Q π π0 := by
        rw [mem_split_branch_upper_iff]
        refine ⟨hx0Q, ?_⟩
        have hpiReal : (π i : ℝ) ≤ -1 := by
          exact_mod_cast hneg
        have hpiHalf : (π i : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by
          nlinarith
        calc
          (π0 : ℝ) + 1
              = (π0 : ℝ) + (1 / 2 : ℝ) - (-(1 / 2 : ℝ)) := by ring
          _ ≤ (π0 : ℝ) + (1 / 2 : ℝ) - (π i : ℝ) / 2 := by
                nlinarith
          _ = Int.realDotProduct π (Function.update x i 0) := by
                rw [hupdate.1, hsplit]
      have hx1Lower : Function.update x i 1 ∈ split_branch_lower Q π π0 := by
        rw [mem_split_branch_lower_iff]
        refine ⟨hx1Q, ?_⟩
        have hpiReal : (π i : ℝ) ≤ -1 := by
          exact_mod_cast hneg
        have hpiHalf : (π i : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by
          nlinarith
        calc
          Int.realDotProduct π (Function.update x i 1)
              = (π0 : ℝ) + (1 / 2 : ℝ) + (π i : ℝ) / 2 := by
                  rw [hupdate.2, hsplit]
          _ ≤ (π0 : ℝ) := by
                nlinarith
      have hx0Hull :
          Function.update x i 0 ∈
            convexHull ℝ (split_branch_lower Q π π0 ∪ split_branch_upper Q π π0) := by
        exact subset_convexHull ℝ _ (Or.inr hx0Upper)
      have hx1Hull :
          Function.update x i 1 ∈
            convexHull ℝ (split_branch_lower Q π π0 ∪ split_branch_upper Q π π0) := by
        exact subset_convexHull ℝ _ (Or.inl hx1Lower)
      exact (convex_convexHull ℝ _).midpoint_mem hx0Hull hx1Hull
  simpa [split_hull, hmid_eq] using hmid

/-- The pure-integer split closure of a convex set containing layer `j` contains layer `j + 1`. -/
theorem halfIntegralLayer_succ_subset_splitClosure
    {n j : ℕ}
    {Q : Set (Fin n → ℝ)}
    (hQ : Convex ℝ Q)
    (hprev : halfIntegralLayer n j ⊆ Q) :
    halfIntegralLayer n (j + 1) ⊆ Q^split := by
  intro x hx
  rw [mem_split_closure_iff]
  intro π π0
  by_cases hxStrip : x ∈ split_strip π.1 π0
  · exact mem_split_hull_of_halfIntegralLayer_mem_strip hprev hx hxStrip
  · have hxPrev : x ∈ Q := halfIntegralLayer_succ_subset_of_convex hQ hprev hx
    by_cases hLower : Int.realDotProduct π.1 x ≤ (π0 : ℝ)
    · exact subset_convexHull ℝ _
        (Or.inl ((mem_split_branch_lower_iff).2 ⟨hxPrev, hLower⟩))
    · have hgt : (π0 : ℝ) < Int.realDotProduct π.1 x := by
        exact lt_of_not_ge hLower
      have hnotUpperLt : ¬ Int.realDotProduct π.1 x < (π0 : ℝ) + 1 := by
        intro hlt
        exact hxStrip ((mem_split_strip_iff).2 ⟨hgt, hlt⟩)
      have hUpper : (π0 : ℝ) + 1 ≤ Int.realDotProduct π.1 x := not_lt.mp hnotUpperLt
      exact subset_convexHull ℝ _
        (Or.inr ((mem_split_branch_upper_iff).2 ⟨hxPrev, hUpper⟩))

/-- For `k < n`, all points in layer `k + 1` survive `k` rounds of pure-integer split closure
of the `n`-dimensional cropped cube. -/
theorem halfIntegralLayer_subset_croppedCubeSplitIterate
    (n k : ℕ)
    (hk : k < n) :
    halfIntegralLayer n (k + 1) ⊆
      croppedCubeSplitIterate n k := by
  induction k generalizing n with
  | zero =>
      intro x hx
      rw [croppedCubeSplitIterate_zero]
      rw [mem_halfIntegralLayer_iff] at hx
      -- The base layer `F₁` is already contained in `P`.
      have hhalfPos :
          0 < (Finset.univ.filter (fun i : Fin n ↦ x i = (1 / 2 : ℝ))).card := by
        rw [hx.1]
        simp
      rcases Finset.card_pos.mp hhalfPos with ⟨i, hi⟩
      exact mem_croppedCube_of_exists_half hx.2 ⟨i, (Finset.mem_filter.mp hi).2⟩
  | succ k ih =>
      rw [croppedCubeSplitIterate_succ]
      exact halfIntegralLayer_succ_subset_splitClosure
        (convex_croppedCubeSplitIterate n k) (ih n (Nat.lt_of_succ_lt hk))

/-- In positive dimension `n`, the all-half point survives `n - 1` rounds of pure-integer split
closure of the cropped cube, so that iterate is nonempty. -/
theorem croppedCubeSplitIterate_pred_nonempty
    (n : ℕ)
    (hn : 0 < n) :
    (croppedCubeSplitIterate n (n - 1)).Nonempty := by
  have hhalf : cubeCenter n ∈ halfIntegralLayer n ((n - 1) + 1) := by
    simpa [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] using
      cubeCenter_mem_halfIntegralLayer n
  refine ⟨cubeCenter n, ?_⟩
  -- The all-half vector lies in `F_n`, and the main inclusion theorem places `F_n` in `P^(n-1)`.
  exact
    halfIntegralLayer_subset_croppedCubeSplitIterate n (n - 1)
      (Nat.sub_lt hn (Nat.succ_pos 0))
      hhalf

end ReasLib.Optimization.IntegerProgramming
