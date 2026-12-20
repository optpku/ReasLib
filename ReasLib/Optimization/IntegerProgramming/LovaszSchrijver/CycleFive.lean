/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.ThetaBody
import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.LiftProject
import ReasLib.LinearAlgebra.Matrix.PentagonGram
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the five-cycle theta body from the semidefinite closure

A Gram matrix built from pentagon vectors puts the constant point
`1 / √5` in the theta body of the five-cycle. The semidefinite
Lovász–Schrijver relaxation of the fractional stable-set polytope
satisfies the odd-cycle inequality that the coordinate sum is at most
two. The test point has sum `√5`, so this relaxation is a proper
subset of the theta body.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.3.
-/

public section

open scoped BigOperators Matrix LovaszSchrijverNotation

namespace SimpleGraph

/-- The five-cycle certificate value `1 / Real.sqrt 5`. -/
private noncomputable def cycleFiveThetaValue : ℝ :=
  1 / Real.sqrt 5

/-- The constant five-cycle certificate point with value
`1 / Real.sqrt 5` in every coordinate. -/
noncomputable def cycleFiveThetaPoint : Fin 5 → ℝ :=
  fun _ ↦ cycleFiveThetaValue

/-- The five-cycle certificate has value `1 / √5` at every vertex. -/
@[simp] theorem cycleFiveThetaPoint_apply (i : Fin 5) :
    cycleFiveThetaPoint i = 1 / Real.sqrt 5 := by
  rw [cycleFiveThetaPoint, cycleFiveThetaValue]

/-- The `Option`-indexed Gram family whose matrix witnesses
`cycleFiveThetaPoint ∈ theta_body (cycleGraph 5)`. -/
private noncomputable def cycleFiveThetaWitnessVectors : Option (Fin 5) → EuclideanSpace ℝ (Fin 3)
  | none => WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
  | some i =>
      WithLp.toLp 2
        (![cycleFiveThetaValue,
          Real.sqrt (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
            Matrix.pentagonVectors i 0,
          Real.sqrt (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
            Matrix.pentagonVectors i 1] :
          Fin 3 → ℝ)

/-- The normalized adjacent cosine value at multiplier `1`. -/
private lemma cycleFiveCosMulOne :
    Real.cos (4 * Real.pi / 5) = (-Real.sqrt 5 + -1) / 4 := by
  simpa [neg_add_rev] using Real.cos_four_pi_div_five

/-- The normalized adjacent cosine value at multiplier `4`. -/
private lemma cycleFiveCosMulFour :
    Real.cos (4 * Real.pi / 5 * 4) = (-Real.sqrt 5 + -1) / 4 := by
  rw [show 4 * Real.pi / 5 * 4 = 16 * Real.pi / 5 by ring]
  simpa [neg_add_rev] using Real.cos_sixteen_pi_div_five

/-- Adjacent pentagon vectors have inner product
`-(1 + Real.sqrt 5) / 4`. -/
private lemma cycleFivePentagonAdjInner {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
    Matrix.gram ℝ Matrix.pentagonVectors i j =
      -(1 + Real.sqrt 5) / 4 := by
  rw [← Matrix.pentagonGram_eq_gram]
  exact Matrix.pentagonGram_apply_of_cycleGraph_adj h

/-- The constant five-cycle certificate value is positive. -/
private lemma cycleFiveThetaValue_pos :
    0 < cycleFiveThetaValue := by
  -- Positivity of `sqrt 5` makes the reciprocal positive.
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  simp [cycleFiveThetaValue, hsqrt_pos]

/-- The constant five-cycle certificate value lies in `[0, 1]`. -/
private lemma cycleFiveThetaValue_le_one :
    cycleFiveThetaValue ≤ 1 := by
  -- Compare `1 / sqrt 5` with `1` using `sqrt 5 > 1`.
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by positivity)]
  have hsqrt_gt_one : 1 < Real.sqrt 5 := by
    nlinarith [hsqrt_sq, Real.sqrt_nonneg 5]
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  unfold cycleFiveThetaValue
  field_simp [hsqrt_pos.ne']
  nlinarith

/-- The diagonal value of the five-cycle theta witness is
`cycleFiveThetaValue`. -/
private lemma cycleFiveThetaValue_diag :
    cycleFiveThetaValue ^ 2 +
      cycleFiveThetaValue * (1 - cycleFiveThetaValue) =
      cycleFiveThetaValue := by
  -- The radial term was chosen so that the diagonal adds back to `α`.
  ring

/-- The adjacent witness inner product cancels to zero. -/
private lemma cycleFiveThetaValue_edge :
    cycleFiveThetaValue ^ 2 +
      (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
        (-(1 + Real.sqrt 5) / 4) = 0 := by
  -- This is the standard `(cycleGraph 5)` cancellation `α + (1 - α) cos (4π/5) = 0`
  -- with `α = 1 / √5`.
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by positivity)]
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  simp [cycleFiveThetaValue]
  field_simp [hsqrt_pos.ne']
  nlinarith

/-- The `some`-indexed witness vectors have an inner product controlled
by the pentagon-vector inner product. -/
private lemma cycleFiveThetaWitnessVectors_some_inner (i j : Fin 5) :
    Matrix.gram ℝ cycleFiveThetaWitnessVectors (some i) (some j) =
      cycleFiveThetaValue ^ 2 +
        (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
          Matrix.gram ℝ Matrix.pentagonVectors i j := by
  -- Expand the `ℝ³` Gram entry and collapse the squared radial factor.
  have hnonneg :
      0 ≤ cycleFiveThetaValue * (1 - cycleFiveThetaValue) := by
    exact mul_nonneg (le_of_lt cycleFiveThetaValue_pos) (sub_nonneg.mpr cycleFiveThetaValue_le_one)
  have hs := Real.sq_sqrt hnonneg
  simp [Matrix.gram_apply, cycleFiveThetaWitnessVectors, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  conv_rhs => rw [← hs]
  ring

/-- The constant point `1 / √5` lies in `theta_body (cycleGraph 5)`. -/
theorem cycleFiveThetaPoint_mem_theta_body :
    cycleFiveThetaPoint ∈ theta_body (cycleGraph 5) := by
  let Y : Matrix (Option (Fin 5)) (Option (Fin 5)) ℝ :=
    Matrix.gram ℝ cycleFiveThetaWitnessVectors
  have hdiagPentagon (v : Fin 5) :
      Matrix.gram ℝ Matrix.pentagonVectors v v = 1 := by
    -- The diagonal pentagon entry is the cosine at angle `0`.
    rw [Matrix.gram_pentagonVectors_apply]
    simp
  refine ⟨Y, Matrix.IsThetaBodyWitness.mk (G := (cycleGraph 5)) ?_ ?_ ?_ ?_ ?_⟩
  · -- The Gram matrix is automatically positive semidefinite.
    simpa [Y] using Matrix.posSemidef_gram ℝ cycleFiveThetaWitnessVectors
  · -- The `none, none` entry is the squared norm of `[1, 0, 0]`.
    change Matrix.gram ℝ cycleFiveThetaWitnessVectors none none = 1
    rw [Matrix.gram_apply]
    rw [inner_self_eq_norm_sq_to_K]
    change ‖WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)‖ ^ 2 = 1
    have hvec : (![1, 0, 0] : Fin 3 → ℝ) = Pi.single (0 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    rw [hvec]
    change ‖PiLp.single 2 (β := fun _ : Fin 3 => ℝ) (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1
    rw [PiLp.norm_single]
    norm_num
  · intro v
    -- The `none` row recovers the constant vector `1 / √5`.
    change Matrix.gram ℝ cycleFiveThetaWitnessVectors none (some v) =
      cycleFiveThetaPoint v
    simp [cycleFiveThetaWitnessVectors, cycleFiveThetaPoint, Matrix.gram_apply,
      PiLp.inner_apply, Fin.sum_univ_three]
  · intro v
    -- The diagonal entry reduces to the scalar identity built into the witness.
    change Matrix.gram ℝ cycleFiveThetaWitnessVectors (some v) (some v) =
      cycleFiveThetaPoint v
    calc
      Matrix.gram ℝ cycleFiveThetaWitnessVectors (some v) (some v)
          = cycleFiveThetaValue ^ 2 +
              (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
                Matrix.gram ℝ Matrix.pentagonVectors v v := by
              exact cycleFiveThetaWitnessVectors_some_inner v v
      _ = cycleFiveThetaValue ^ 2 +
            (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) * 1 := by
              rw [hdiagPentagon v]
      _ = cycleFiveThetaPoint v := by
              simpa [cycleFiveThetaPoint] using cycleFiveThetaValue_diag
  · intro u v huv
    -- Adjacent entries cancel to `0` once the pentagon Gram entry is normalized.
    change Matrix.gram ℝ cycleFiveThetaWitnessVectors (some u) (some v) = 0
    calc
      Matrix.gram ℝ cycleFiveThetaWitnessVectors (some u) (some v)
          = cycleFiveThetaValue ^ 2 +
              (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
                Matrix.gram ℝ Matrix.pentagonVectors u v := by
              exact cycleFiveThetaWitnessVectors_some_inner u v
      _ = cycleFiveThetaValue ^ 2 +
            (cycleFiveThetaValue * (1 - cycleFiveThetaValue)) *
              (-(1 + Real.sqrt 5) / 4) := by
              rw [cycleFivePentagonAdjInner huv]
      _ = 0 := cycleFiveThetaValue_edge

/-- Every `N(FRAC(cycleGraph 5))` point lies in the coordinate lift-project hull
for coordinate `0`. -/
private theorem cycleFiveNSubsetCoordinateLiftProjectHullZero :
    N(FRAC(cycleGraph 5)) ⊆ coordinate_lift_project_hull (FRAC(cycleGraph 5)) 0 := by
  -- Specialize the canonical coordinate-hull containment theorem to `FRAC(cycleGraph 5)` and `j = 0`.
  refine lovasz_schrijver_N_subset_coordinate_lift_project_hull (P := FRAC(cycleGraph 5)) ?_ 0
  intro x hx
  rw [mem_prefix_unit_box_iff]
  rw [mem_fractional_stable_set_polytope_iff] at hx
  exact hx.1

/-- Every point of `FRAC(cycleGraph 5)` with `x 0 = 0` satisfies
`∑ i, x i ≤ 2`. -/
private lemma cycleFiveFracZeroSection_sum_le_two
    {x : Fin 5 → ℝ}
    (hx : x ∈ FRAC(cycleGraph 5))
    (hx0 : x 0 = 0) :
    ∑ i : Fin 5, x i ≤ 2 := by
  -- With the `0`th coordinate fixed to `0`, the two disjoint path-edge inequalities already
  -- bound the remaining four coordinates by `2`.
  rw [mem_fractional_stable_set_polytope_iff] at hx
  rcases hx with ⟨-, hxEdge⟩
  have h12 : x 1 + x 2 ≤ 1 := hxEdge (by decide : (cycleGraph 5).Adj 1 2)
  have h34 : x 3 + x 4 ≤ 1 := hxEdge (by decide : (cycleGraph 5).Adj 3 4)
  simp [Fin.sum_univ_five, hx0]
  nlinarith

/-- Every point of `FRAC(cycleGraph 5)` with `x 0 = 1` satisfies
`∑ i, x i ≤ 2`. -/
private lemma cycleFiveFracOneSection_sum_le_two
    {x : Fin 5 → ℝ}
    (hx : x ∈ FRAC(cycleGraph 5))
    (hx0 : x 0 = 1) :
    ∑ i : Fin 5, x i ≤ 2 := by
  -- The neighbors of vertex `0` must vanish, and the remaining edge inequality bounds the
  -- opposite pair.
  rw [mem_fractional_stable_set_polytope_iff] at hx
  rcases hx with ⟨-, hxEdge⟩
  have h01 : x 0 + x 1 ≤ 1 := hxEdge (by decide : (cycleGraph 5).Adj 0 1)
  have h04 : x 0 + x 4 ≤ 1 := hxEdge (by decide : (cycleGraph 5).Adj 0 4)
  have h23 : x 2 + x 3 ≤ 1 := hxEdge (by decide : (cycleGraph 5).Adj 2 3)
  simp [Fin.sum_univ_five, hx0]
  nlinarith

/-- Every point of the coordinate lift-project hull
`coordinate_lift_project_hull (FRAC(cycleGraph 5)) 0` satisfies the odd-cycle inequality
`∑ i, x i ≤ 2`. -/
private lemma cycleFiveCoordinateLiftProjectHullZero_sum_le_two
    {x : Fin 5 → ℝ}
    (hx : x ∈ coordinate_lift_project_hull (FRAC(cycleGraph 5)) 0) :
    ∑ i : Fin 5, x i ≤ 2 := by
  rw [coordinate_lift_project_hull_def] at hx
  let S : Set (Fin 5 → ℝ) :=
    {y : Fin 5 → ℝ | ∑ i : Fin 5, y i ≤ 2}
  have hsubset :
      ((FRAC(cycleGraph 5) ∩ {y : Fin 5 → ℝ | y 0 = 0}) ∪
        (FRAC(cycleGraph 5) ∩ {y : Fin 5 → ℝ | y 0 = 1})) ⊆ S := by
    intro y hy
    rcases hy with ⟨hyFrac, hy0⟩ | ⟨hyFrac, hy1⟩
    · exact cycleFiveFracZeroSection_sum_le_two hyFrac hy0
    · exact cycleFiveFracOneSection_sum_le_two hyFrac hy1
  have hconvex : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    -- The odd-cycle halfspace is convex because the coordinate sum is affine.
    dsimp [S] at hy hz ⊢
    simp [Fin.sum_univ_five] at hy hz ⊢
    nlinarith
  exact convexHull_min hsubset hconvex hx

/-- The five-cycle point `cycleFiveThetaPoint` is not in
`N₊(FRAC(cycleGraph 5))`. -/
lemma cycleFiveThetaPoint_not_mem_NPlusFrac :
    cycleFiveThetaPoint ∉ N₊(FRAC(cycleGraph 5)) := by
  intro hxNplus
  have hxN : cycleFiveThetaPoint ∈ N(FRAC(cycleGraph 5)) := by
    exact lovasz_schrijver_N_plus_subset_N (FRAC(cycleGraph 5)) hxNplus
  have hxCoord :
      cycleFiveThetaPoint ∈ coordinate_lift_project_hull (FRAC(cycleGraph 5)) 0 := by
    exact cycleFiveNSubsetCoordinateLiftProjectHullZero hxN
  have hsum_le_two :
      ∑ i : Fin 5, cycleFiveThetaPoint i ≤ 2 := by
    exact cycleFiveCoordinateLiftProjectHullZero_sum_le_two hxCoord
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by positivity)]
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  have hsum_eq :
      ∑ i : Fin 5, cycleFiveThetaPoint i = Real.sqrt 5 := by
    simp [cycleFiveThetaPoint, cycleFiveThetaValue]
    field_simp [hsqrt_pos.ne']
    nlinarith
  have hsqrt_gt_two : 2 < Real.sqrt 5 := by
    nlinarith [hsqrt_sq, Real.sqrt_nonneg 5]
  rw [hsum_eq] at hsum_le_two
  linarith

/-- The five-cycle gives a strict inclusion
`N₊(FRAC(cycleGraph 5)) ⊂ theta_body (cycleGraph 5)`. -/
theorem cycleFive_NPlusFrac_ssubset_theta_body :
    N₊(FRAC(cycleGraph 5)) ⊂ theta_body (cycleGraph 5) := by
  rw [Set.ssubset_def]
  -- Combine the inclusion already proved above with the explicit counterexample point.
  refine ⟨lovasz_schrijver_N_plus_frac_subset_theta_body (G := (cycleGraph 5)), ?_⟩
  intro hsubset
  exact
    cycleFiveThetaPoint_not_mem_NPlusFrac
      (hsubset cycleFiveThetaPoint_mem_theta_body)

/-- For some graph on `Fin n`, the semidefinite Lovász–Schrijver relaxation of the fractional
stable-set polytope is strictly contained in its theta body. -/
theorem _root_.exists_NPlusFrac_ssubset_theta_body :
    ∃ n : ℕ, ∃ H : SimpleGraph (Fin n),
      N₊(FRAC(H)) ⊂ theta_body H := by
  exact ⟨5, cycleGraph 5, cycleFive_NPlusFrac_ssubset_theta_body⟩

end SimpleGraph
