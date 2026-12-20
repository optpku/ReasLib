/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CycleGraph
public import ReasLib.Optimization.IntegerProgramming.ThetaBody
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.LiftProject
import ReasLib.LinearAlgebra.Matrix.PentagonGram
import ReasLib.Optimization.MaxCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stable-set relaxations of the five-cycle

The edge and clique relaxations agree. The stable-set polytope is strictly contained
in the theta body, which is strictly contained in the clique relaxation. The constant
`1 / √5` vector and the all-half vector witness the two strict inclusions, respectively.
Fixing any coordinate to zero or one and taking the convex hull of the two branches
recovers the stable-set polytope. One semidefinite Lovász–Schrijver step on the
fractional relaxation therefore lies strictly inside the theta body.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 10.
-/

public section

open scoped BigOperators LovaszSchrijverNotation Matrix

namespace SimpleGraph.CycleFive

noncomputable section

/-- Every clique of the five-cycle has at most two vertices. -/
private lemma c5Clique_card_le_two
    (K : Finset (Fin 5)) (hK : (cycleGraph 5).IsClique K) :
    K.card ≤ 2 := by
  -- The five-cycle is triangle-free, so a clique cannot have three vertices.
  revert hK K
  decide

/-- Every stable set of the five-cycle has at most two vertices. -/
private lemma c5Indep_card_le_two
    (s : Finset (Fin 5)) (hs : (cycleGraph 5).IsIndepSet s) :
    s.card ≤ 2 := by
  -- This is the finite-cycle combinatorics used in the odd-cycle inequality.
  revert hs s
  decide

/-- The indicator of a stable pair at cyclic distance two belongs to the five-cycle
stable-set polytope. -/
private lemma cycleTwoStepPairPoint_mem_stableSetPolytope (j : Fin 5) :
    (Pi.single j (1 : ℝ) + Pi.single (finRotate 5 (finRotate 5 j)) 1 : Fin 5 → ℝ) ∈
      stableSetPolytope (cycleGraph 5) := by
  have hne : j ≠ (finRotate 5 (finRotate 5 j)) := by
    revert j
    decide
  have hindep : (cycleGraph 5).IsIndepSet ({j, finRotate 5 (finRotate 5 j)} : Finset (Fin 5)) := by
    revert j
    decide
  convert add_single_mem_stableSetPolytope_of_isIndepSet_pair (cycleGraph 5) hne
    (by simpa only [Finset.coe_pair] using hindep) using 1
  ext i
  by_cases h₁ : i = j <;> by_cases h₂ : i = (finRotate 5 (finRotate 5 j)) <;>
    simp [Pi.single_apply, h₁, h₂]

/-- The indicator of a stable pair at cyclic distance three belongs to the five-cycle
stable-set polytope. -/
private lemma cycleThreeStepPairPoint_mem_stableSetPolytope (j : Fin 5) :
    (Pi.single j (1 : ℝ) + Pi.single (finRotate 5 (finRotate 5 (finRotate 5 j))) 1 :
      Fin 5 → ℝ) ∈
      stableSetPolytope (cycleGraph 5) := by
  have hne : j ≠ (finRotate 5 (finRotate 5 (finRotate 5 j))) := by
    revert j
    decide
  have hindep : (cycleGraph 5).IsIndepSet
      ({j, finRotate 5 (finRotate 5 (finRotate 5 j))} : Finset (Fin 5)) := by
    revert j
    decide
  convert add_single_mem_stableSetPolytope_of_isIndepSet_pair (cycleGraph 5) hne
    (by simpa only [Finset.coe_pair] using hindep) using 1
  ext i
  by_cases h₁ : i = j <;> by_cases h₂ : i = (finRotate 5 (finRotate 5 (finRotate 5 j))) <;>
    simp [Pi.single_apply, h₁, h₂]

/-- Every stable-set indicator of the five-cycle satisfies the fractional relaxation constraints. -/
private lemma stableSetIndicator_mem_fractionalStableSetPolytope
    {s : Finset (Fin 5)} (hs : (cycleGraph 5).IsIndepSet s) :
    stableSetIndicator s ∈ FRAC(cycleGraph 5) := by
  -- The indicator is binary and no cycle edge can meet the stable set twice.
  rw [mem_fractional_stable_set_polytope_iff]
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hv : v ∈ s
    · simp [stableSetIndicator, hv]
    · simp [stableSetIndicator, hv]
  · intro u v huv
    by_cases hu : u ∈ s
    · by_cases hv : v ∈ s
      · exact False.elim ((hs hu hv huv.ne) huv)
      · simp [stableSetIndicator, hu, hv]
    · by_cases hv : v ∈ s
      · simp [stableSetIndicator, hu, hv]
      · simp [stableSetIndicator, hu, hv]

/-- The fractional stable-set relaxation of the five-cycle equals its clique relaxation
because every clique has at most two vertices. -/
theorem frac_eq_clique_relaxation :
    FRAC(cycleGraph 5) = K(cycleGraph 5) :=
  frac_eq_clique_relaxation_of_clique_card_le_two (cycleGraph 5) c5Clique_card_le_two

/-- The zero vector is the indicator of the empty stable set of the five-cycle. -/
private lemma cycleZeroPoint_mem_stableSetPolytope :
    (0 : Fin 5 → ℝ) ∈ stableSetPolytope (cycleGraph 5) := by
  simpa only [stableSetIndicator_empty] using
    (stableSetIndicator_mem_stableSetPolytope (cycleGraph 5)
      (by simp : (cycleGraph 5).IsIndepSet (∅ : Finset (Fin 5))))

/-- Every point of the five-cycle stable-set polytope satisfies the odd-cycle inequality
`∑ i, x i ≤ 2`. -/
private lemma stableSetPolytope_sum_le_two
    {x : Fin 5 → ℝ} (hx : x ∈ stableSetPolytope (cycleGraph 5)) :
    ∑ i : Fin 5, x i ≤ 2 := by
  -- Apply the generic vertex-valid inequality transfer to the all-ones linear form.
  have hdot :
      (fun _ : Fin 5 ↦ (1 : ℝ)) ⬝ᵥ x ≤ 2 := by
    refine dotProduct_le_of_mem_stableSetPolytope (cycleGraph 5) ?_ hx
    intro s hs
    have hsCard : (s.card : ℝ) ≤ 2 := by
      exact_mod_cast c5Indep_card_le_two s hs
    simpa [dotProduct, sum_stableSetIndicator_eq_card] using hsCard
  simpa [dotProduct] using hdot

/-- The stable-set polytope of the five-cycle is convex. -/
private lemma convex_stableSetPolytope :
    Convex ℝ (stableSetPolytope (cycleGraph 5)) := by
  -- The stable-set polytope is a convex hull by definition.
  simpa [stableSetPolytope_eq_convexHull] using
    (convex_convexHull ℝ (stableSetVertices (cycleGraph 5)))

/-- A finite convex combination of points in the five-cycle stable-set polytope belongs
to that polytope. -/
private lemma mem_stableSetPolytope_of_exists_fintype
    {ι : Type*} [Fintype ι] {x : Fin 5 → ℝ}
    (w : ι → ℝ) (z : ι → Fin 5 → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hz : ∀ i, z i ∈ stableSetPolytope (cycleGraph 5))
    (hx : ∑ i, w i • z i = x) :
    x ∈ stableSetPolytope (cycleGraph 5) := by
  rw [← hx]
  exact convex_stableSetPolytope.sum_mem (fun i _ ↦ hw_nonneg i) hw_sum (fun i _ ↦ hz i)

/-- The scalar `1 / Real.sqrt 5`. -/
private noncomputable def constantInvSqrtFiveValue : ℝ :=
  1 / Real.sqrt 5

/-- The constant vector with value `1 / Real.sqrt 5` on the five-cycle. -/
private noncomputable def constantInvSqrtFive : Fin 5 → ℝ :=
  fun _ ↦ constantInvSqrtFiveValue

/-- The theta-body Gram family for the constant point `α = 1 / √5` has vector
`(1, 0, 0)` at `none` and vectors with first coordinate `α` and planar part
given by the pentagon vectors scaled by `√(α * (1 - α))` at the vertices. -/
private noncomputable def constantInvSqrtFiveWitnessVectors :
    Option (Fin 5) → EuclideanSpace ℝ (Fin 3)
  | none => WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
  | some i =>
      WithLp.toLp 2
        (![constantInvSqrtFiveValue,
          Real.sqrt (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
            Matrix.pentagonVectors i 0,
          Real.sqrt (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
            Matrix.pentagonVectors i 1] :
          Fin 3 → ℝ)

/-- The scalar `1 / √5` is positive. -/
private lemma constantInvSqrtFive_pos :
    0 < constantInvSqrtFiveValue := by
  -- Positivity of `sqrt 5` makes its reciprocal positive.
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  unfold constantInvSqrtFiveValue
  exact one_div_pos.mpr hsqrt_pos

/-- The scalar `1 / √5` is at most one. -/
private lemma constantInvSqrtFive_le_one :
    constantInvSqrtFiveValue ≤ 1 := by
  -- Compare the reciprocal with `1` using `Real.sqrt 5 > 1`.
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by positivity)]
  have hsqrt_gt_one : 1 < Real.sqrt 5 := by
    nlinarith [hsqrt_sq, Real.sqrt_nonneg 5]
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  unfold constantInvSqrtFiveValue
  field_simp [hsqrt_pos.ne']
  nlinarith

/-- For `α = 1 / √5`, the squared first coordinate and squared radial scale sum to `α`. -/
private lemma constantInvSqrtFive_diag :
    constantInvSqrtFiveValue ^ 2 +
      constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue) =
      constantInvSqrtFiveValue := by
  -- The radial term was chosen so that the diagonal adds back to the first coordinate.
  ring

/-- For `α = 1 / √5`, the pentagon inner product along a cycle edge cancels
the squared first coordinate after scaling by `α * (1 - α)`. -/
private lemma constantInvSqrtFive_edge :
    constantInvSqrtFiveValue ^ 2 +
      (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
        (-(1 + Real.sqrt 5) / 4) = 0 := by
  -- This is the standard five-cycle cancellation `α + (1 - α) cos (4π/5) = 0`.
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by positivity)]
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  simp [constantInvSqrtFiveValue]
  field_simp [hsqrt_pos.ne']
  nlinarith

/-- The Gram entry between two vertex vectors is `α²` plus the corresponding planar
pentagon Gram entry scaled by `α * (1 - α)`, where `α = 1 / √5`. -/
private lemma constantInvSqrtFiveWitnessVectors_some_inner (i j : Fin 5) :
    Matrix.gram ℝ constantInvSqrtFiveWitnessVectors (some i) (some j) =
      constantInvSqrtFiveValue ^ 2 +
        (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
          Matrix.gram ℝ Matrix.pentagonVectors i j := by
  -- Expand the `ℝ³` Gram entry and collapse the squared radial factor once.
  have hnonneg :
      0 ≤ constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue) := by
    exact mul_nonneg (le_of_lt constantInvSqrtFive_pos) (sub_nonneg.mpr constantInvSqrtFive_le_one)
  have hs :
      Real.sqrt (constantInvSqrtFiveValue - constantInvSqrtFiveValue ^ 2) ^ 2 =
        constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue) := by
    have hrewrite :
        constantInvSqrtFiveValue - constantInvSqrtFiveValue ^ 2 =
          constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue) := by
      ring
    rw [hrewrite]
    exact Real.sq_sqrt hnonneg
  simp [Matrix.gram_apply, constantInvSqrtFiveWitnessVectors, Matrix.pentagonVectors,
    PiLp.inner_apply, Fin.sum_univ_three]
  ring_nf
  rw [hs]
  ring

/-- The constant point `1 / √5` belongs to the theta body of the five-cycle. -/
private lemma constantInvSqrtFive_mem_thetaBody :
    constantInvSqrtFive ∈ theta_body (cycleGraph 5) := by
  -- Use the pentagon Gram entries to compute the lifted Gram matrix.
  let Y : Matrix (Option (Fin 5)) (Option (Fin 5)) ℝ :=
    Matrix.gram ℝ constantInvSqrtFiveWitnessVectors
  have hdiagPentagon (v : Fin 5) :
      Matrix.gram ℝ Matrix.pentagonVectors v v = 1 := by
    -- The diagonal pentagon entry is the cosine at angle `0`.
    rw [Matrix.gram_pentagonVectors_apply]
    simp
  refine ⟨Y, Matrix.IsThetaBodyWitness.mk (G := cycleGraph 5) ?_ ?_ ?_ ?_ ?_⟩
  · -- The Gram matrix is automatically positive semidefinite.
    simpa [Y] using Matrix.posSemidef_gram ℝ constantInvSqrtFiveWitnessVectors
  · -- The `none, none` entry is the squared norm of `[1, 0, 0]`.
    change Matrix.gram ℝ constantInvSqrtFiveWitnessVectors none none = 1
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
    change Matrix.gram ℝ constantInvSqrtFiveWitnessVectors none (some v) =
      constantInvSqrtFive v
    simp [constantInvSqrtFiveWitnessVectors, constantInvSqrtFive, Matrix.gram_apply,
      PiLp.inner_apply, Fin.sum_univ_three]
  · intro v
    -- The diagonal entry collapses to the scalar identity built into the witness.
    change Matrix.gram ℝ constantInvSqrtFiveWitnessVectors (some v) (some v) =
      constantInvSqrtFive v
    calc
      Matrix.gram ℝ constantInvSqrtFiveWitnessVectors (some v) (some v)
          = constantInvSqrtFiveValue ^ 2 +
              (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
                Matrix.gram ℝ Matrix.pentagonVectors v v := by
              exact constantInvSqrtFiveWitnessVectors_some_inner v v
      _ = constantInvSqrtFiveValue ^ 2 +
            (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) * 1 := by
              rw [hdiagPentagon v]
      _ = constantInvSqrtFive v := by
              simpa [constantInvSqrtFive] using constantInvSqrtFive_diag
  · intro u v huv
    -- Adjacent entries cancel to `0` once the pentagon Gram entry is normalized.
    change Matrix.gram ℝ constantInvSqrtFiveWitnessVectors (some u) (some v) = 0
    have hPentagonGram :
        Matrix.gram ℝ Matrix.pentagonVectors u v =
          Matrix.pentagonGram u v := by
      simpa using congrArg (fun M ↦ M u v) Matrix.pentagonGram_eq_gram.symm
    calc
      Matrix.gram ℝ constantInvSqrtFiveWitnessVectors (some u) (some v)
          = constantInvSqrtFiveValue ^ 2 +
              (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
                Matrix.gram ℝ Matrix.pentagonVectors u v := by
              exact constantInvSqrtFiveWitnessVectors_some_inner u v
      _ = constantInvSqrtFiveValue ^ 2 +
            (constantInvSqrtFiveValue * (1 - constantInvSqrtFiveValue)) *
              (-(1 + Real.sqrt 5) / 4) := by
              rw [hPentagonGram, Matrix.pentagonGram_apply_of_cycleGraph_adj huv]
      _ = 0 := constantInvSqrtFive_edge

/-- The constant point `1 / √5` lies outside the five-cycle stable-set polytope
because it violates the odd-cycle inequality. -/
private lemma constantInvSqrtFive_not_mem_stableSetPolytope :
    constantInvSqrtFive ∉ stableSetPolytope (cycleGraph 5) := by
  -- Compare the explicit coordinate sum `√5` against the odd-cycle inequality on `stableSetPolytope (cycleGraph 5)`.
  intro hx
  have hsum_le_two :
      ∑ i : Fin 5, constantInvSqrtFive i ≤ 2 := stableSetPolytope_sum_le_two hx
  have hsqrt_sq : (Real.sqrt 5) ^ 2 = 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by positivity)]
  have hsqrt_pos : 0 < Real.sqrt 5 := by
    exact Real.sqrt_pos.2 (by positivity)
  have hsum_eq :
      ∑ i : Fin 5, constantInvSqrtFive i = Real.sqrt 5 := by
    simp [constantInvSqrtFive, constantInvSqrtFiveValue]
    field_simp [hsqrt_pos.ne']
    nlinarith
  have hsqrt_gt_two : 2 < Real.sqrt 5 := by
    nlinarith [hsqrt_sq, Real.sqrt_nonneg 5]
  rw [hsum_eq] at hsum_le_two
  linarith

/-- The constant vector with value one half on the five-cycle. -/
private def halfPoint : Fin 5 → ℝ :=
  fun _ ↦ (1 / 2 : ℝ)

/-- The constant half-point belongs to the clique relaxation of the five-cycle. -/
private lemma halfPoint_mem_clique_relaxation :
    halfPoint ∈ K(cycleGraph 5) := by
  rw [← frac_eq_clique_relaxation]
  rw [mem_fractional_stable_set_polytope_iff]
  refine ⟨?_, ?_⟩
  · intro v
    norm_num [halfPoint]
  · intro u v huv
    norm_num [halfPoint]

/-- The constant half-point lies outside the theta body of the five-cycle. -/
private lemma halfPoint_not_mem_thetaBody :
    halfPoint ∉ theta_body (cycleGraph 5) := by
  intro hx
  rw [mem_theta_body_iff] at hx
  rcases hx with ⟨Y, hY⟩
  let χ : Fin 5 → ℝ := halfPoint
  have hZ : max_cut_sdp'_feasible χ Y := by
    -- Reuse the affine equalities of the theta-body witness as a lifted max-cut witness.
    refine max_cut_sdp'_feasible.mk ?_ ?_ ?_ ?_ ?_
    · exact Matrix.IsThetaBodyWitness.posSemidef (G := cycleGraph 5) hY
    · exact Matrix.IsThetaBodyWitness.apply_none_none (G := cycleGraph 5) hY
    · intro v
      exact Matrix.IsThetaBodyWitness.apply_none_some (G := cycleGraph 5) hY v
    · intro v
      exact Matrix.IsThetaBodyWitness.apply_some_none (G := cycleGraph 5) hY v
    · intro v
      exact Matrix.IsThetaBodyWitness.apply_some_some (G := cycleGraph 5) hY v
  let B : Matrix (Fin 5) (Option (Fin 5)) ℝ := fun u i =>
    match i with
    | none => 1
    | some u' => if u' = u then -2 else 0
  let X : Matrix (Fin 5) (Fin 5) ℝ :=
    fun u v ↦ 1 - 2 * χ u - 2 * χ v + 4 * Y (some u) (some v)
  have hX : goemans_williamson_feasible X := by
    -- The affine Max-Cut bridge turns the theta witness into a GW witness.
    refine goemans_williamson_feasible.mk ?_ ?_
    · have hXeq : X = B * Y * B.conjTranspose := by
        ext u v
        exact (liftedBridgeMatrix_apply χ Y hZ u v).symm
      rw [hXeq]
      exact (max_cut_sdp'_feasible.posSemidef hZ).mul_mul_conjTranspose_same B
    · intro v
      simp [X, χ, halfPoint, Matrix.IsThetaBodyWitness.apply_some_some (G := cycleGraph 5) hY]
      ring
  have hXedge {u v : Fin 5} (huv : (cycleGraph 5).Adj u v) : X u v = -1 := by
    -- On edges, the theta-body witness vanishes, so the bridge matrix yields `-1`.
    calc
      X u v = 1 - 2 * χ u - 2 * χ v + 4 * Y (some u) (some v) := rfl
      _ = 1 - 2 * (1 / 2 : ℝ) - 2 * (1 / 2 : ℝ) + 4 * 0 := by
            simp [
              χ,
              halfPoint,
              Matrix.IsThetaBodyWitness.apply_some_some_eq_zero_of_adj (G := cycleGraph 5) hY huv
            ]
      _ = -1 := by ring
  have hplusZero {u v : Fin 5} (huv : (cycleGraph 5).Adj u v) :
      X *ᵥ (Pi.single u (1 : ℝ) + Pi.single v 1) = 0 := by
    -- The PSD quadratic form vanishes on `e_u + e_v`, so the vector lies in the kernel.
    have hquad :
        (Pi.single u (1 : ℝ) + Pi.single v 1) ⬝ᵥ
            (X *ᵥ (Pi.single u (1 : ℝ) + Pi.single v 1)) = 0 := by
      rw [goemansWilliamsonEdgePlusEval (hX := hX) u v, hXedge huv, hXedge huv.symm]
      ring
    exact
      ((goemans_williamson_feasible.posSemidef hX).dotProduct_mulVec_zero_iff
        (x := Pi.single u (1 : ℝ) + Pi.single v 1)).1 <| by
          simpa using hquad
  have hrow {u v : Fin 5} (huv : (cycleGraph 5).Adj u v) :
      X 0 u + X 0 v = 0 := by
    -- Read the `0`th coordinate of the kernel relation for `e_u + e_v`.
    have hvec := congrArg (fun z : Fin 5 → ℝ ↦ z 0) (hplusZero huv)
    simpa [Matrix.mulVec_add, Matrix.mulVec_single_one] using hvec
  have hdiag0 : X 0 0 = 1 := goemans_williamson_feasible.diag_eq_one hX 0
  have h01 : X 0 1 = -1 := by
    have h01sum : X 0 0 + X 0 1 = 0 := hrow (by decide : (cycleGraph 5).Adj 0 1)
    nlinarith
  have h02 : X 0 2 = 1 := by
    have h12sum : X 0 1 + X 0 2 = 0 := hrow (by decide : (cycleGraph 5).Adj 1 2)
    nlinarith
  have h03 : X 0 3 = -1 := by
    have h23sum : X 0 2 + X 0 3 = 0 := hrow (by decide : (cycleGraph 5).Adj 2 3)
    nlinarith
  have h04 : X 0 4 = 1 := by
    have h34sum : X 0 3 + X 0 4 = 0 := hrow (by decide : (cycleGraph 5).Adj 3 4)
    nlinarith
  have hdiag0' : X 0 0 = -1 := by
    have h40sum : X 0 4 + X 0 0 = 0 := hrow (by decide : (cycleGraph 5).Adj 4 0)
    nlinarith
  linarith

/-- A point of the five-cycle fractional relaxation with coordinate `j` equal to one
belongs to the stable-set polytope. -/
private lemma fracFaceAtOne_subset_stableSetPolytope
    {j : Fin 5} {x : Fin 5 → ℝ}
    (hx : x ∈ FRAC(cycleGraph 5)) (hxj : x j = 1) :
    x ∈ stableSetPolytope (cycleGraph 5) := by
  -- Express the face point in the triangle spanned by the three stable vertices through `j`.
  rw [mem_fractional_stable_set_polytope_iff] at hx
  rcases hx with ⟨hx_box, hx_edge⟩
  let j1 : Fin 5 := finRotate 5 j
  let j2 : Fin 5 := finRotate 5 j1
  let j3 : Fin 5 := finRotate 5 j2
  let j4 : Fin 5 := finRotate 5 j3
  have hjj1 : (cycleGraph 5).Adj j j1 := by
    dsimp [j1]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j
  have hj4j : (cycleGraph 5).Adj j4 j := by
    dsimp [j1, j2, j3, j4]
    fin_cases j <;> decide
  have hj2j3 : (cycleGraph 5).Adj j2 j3 := by
    dsimp [j1, j2, j3]
    fin_cases j <;> decide
  have hxj1_zero : x j1 = 0 := by
    -- The edge inequality on `jj1` forces the clockwise neighbor to vanish.
    have hsum : x j + x j1 ≤ 1 := hx_edge hjj1
    have hnonneg : 0 ≤ x j1 := (hx_box j1).1
    linarith
  have hxj4_zero : x j4 = 0 := by
    -- The edge inequality on `j4j` forces the counterclockwise neighbor to vanish.
    have hsum : x j4 + x j ≤ 1 := hx_edge hj4j
    have hnonneg : 0 ≤ x j4 := (hx_box j4).1
    linarith
  have hxj2_nonneg : 0 ≤ x j2 := (hx_box j2).1
  have hxj3_nonneg : 0 ≤ x j3 := (hx_box j3).1
  have hxj2j3_le : x j2 + x j3 ≤ 1 := hx_edge hj2j3
  have hbase_nonneg : 0 ≤ 1 - x j2 - x j3 := by
    linarith
  -- The remaining coordinates lie in the triangle spanned by `e_j`, `e_j + e_{j+2}`,
  -- and `e_j + e_{j+3}`.
  refine mem_stableSetPolytope_of_exists_fintype
    (ι := Fin 3)
    (w := fun
      | 0 => 1 - x j2 - x j3
      | 1 => x j2
      | 2 => x j3)
    (z := fun
      | 0 => Pi.single j (1 : ℝ)
      | 1 => Pi.single j (1 : ℝ) + Pi.single j2 1
      | 2 => Pi.single j (1 : ℝ) + Pi.single j3 1)
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hbase_nonneg
    · exact hxj2_nonneg
    · exact hxj3_nonneg
  · rw [Fin.sum_univ_three]
    ring
  · intro i
    fin_cases i
    · convert single_mem_stableSetPolytope (cycleGraph 5) j using 1
      ext i
      by_cases hi : i = j <;> simp [hi]
    · simpa [j1, j2] using cycleTwoStepPairPoint_mem_stableSetPolytope j
    · simpa [j1, j2, j3] using cycleThreeStepPairPoint_mem_stableSetPolytope j
  · -- Compare all five coordinates against the explicit barycentric formula.
    have hj1_ne_j : j1 ≠ j := by
      dsimp [j1]
      fin_cases j <;> decide
    have hj2_ne_j : j2 ≠ j := by
      dsimp [j1, j2]
      fin_cases j <;> decide
    have hj3_ne_j : j3 ≠ j := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj4_ne_j : j4 ≠ j := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj1_ne_j2 : j1 ≠ j2 := by
      dsimp [j1, j2]
      fin_cases j <;> decide
    have hj1_ne_j3 : j1 ≠ j3 := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj2_ne_j3 : j2 ≠ j3 := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj4_ne_j2 : j4 ≠ j2 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj4_ne_j3 : j4 ≠ j3 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    ext i
    have hi_cases : i = j ∨ i = j1 ∨ i = j2 ∨ i = j3 ∨ i = j4 := by
      fin_cases i <;> fin_cases j <;> simp [j1, j2, j3, j4]
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl
    · rw [Fin.sum_univ_three]
      simp [hj2_ne_j.symm, hj3_ne_j.symm]
      ring_nf
      exact hxj.symm
    · rw [Fin.sum_univ_three]
      simpa [Pi.single_apply, hj1_ne_j, hj1_ne_j2, hj1_ne_j3] using hxj1_zero.symm
    · rw [Fin.sum_univ_three]
      simp [hj2_ne_j, hj2_ne_j3]
    · rw [Fin.sum_univ_three]
      simp [hj3_ne_j, hj2_ne_j3]
    · rw [Fin.sum_univ_three]
      simpa [Pi.single_apply, hj4_ne_j, hj4_ne_j2, hj4_ne_j3] using hxj4_zero.symm

/-- A point of the five-cycle fractional relaxation with `x j = 0` belongs to the
stable-set polytope when the successor's coordinate is at most the predecessor's. -/
private lemma fracFaceAtZero_of_leftEndpointLeRightEndpoint
    {j : Fin 5} {x : Fin 5 → ℝ}
    (hx : x ∈ FRAC(cycleGraph 5)) (hxj : x j = 0)
    (horder :
      x (finRotate 5 j) ≤
        x (finRotate 5 (finRotate 5 (finRotate 5 (finRotate 5 j))))) :
    x ∈ stableSetPolytope (cycleGraph 5) := by
  -- Use the endpoint order `x j1 ≤ x j4` and all three stable pairs of the path.
  rw [mem_fractional_stable_set_polytope_iff] at hx
  rcases hx with ⟨hx_box, hx_edge⟩
  let j1 : Fin 5 := finRotate 5 j
  let j2 : Fin 5 := finRotate 5 j1
  let j3 : Fin 5 := finRotate 5 j2
  let j4 : Fin 5 := finRotate 5 j3
  have hj1j2 : (cycleGraph 5).Adj j1 j2 := by
    dsimp [j2]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j1
  have hj2j3 : (cycleGraph 5).Adj j2 j3 := by
    dsimp [j3]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j2
  have hj3j4 : (cycleGraph 5).Adj j3 j4 := by
    dsimp [j4]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j3
  have hxj1_nonneg : 0 ≤ x j1 := (hx_box j1).1
  have hxj2_nonneg : 0 ≤ x j2 := (hx_box j2).1
  have hxj3_nonneg : 0 ≤ x j3 := (hx_box j3).1
  have hxj4_nonneg : 0 ≤ x j4 := (hx_box j4).1
  have hxj1j2_le : x j1 + x j2 ≤ 1 := hx_edge hj1j2
  have hxj2j3_le : x j2 + x j3 ≤ 1 := hx_edge hj2j3
  have hxj3j4_le : x j3 + x j4 ≤ 1 := hx_edge hj3j4
  let a : ℝ := max 0 (x j1 + x j2 + x j3 - 1)
  let b : ℝ := x j1 - a
  let c : ℝ := max 0 (x j2 + x j3 + x j4 - 1)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact le_max_left _ _
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact le_max_left _ _
  have ha_le_j1 : a ≤ x j1 := by
    dsimp [a]
    refine max_le_iff.mpr ⟨hxj1_nonneg, ?_⟩
    linarith [hxj2j3_le]
  have ha_le_j3 : a ≤ x j3 := by
    dsimp [a]
    refine max_le_iff.mpr ⟨hxj3_nonneg, ?_⟩
    linarith [hxj1j2_le]
  have hc_le_j2 : c ≤ x j2 := by
    dsimp [c]
    refine max_le_iff.mpr ⟨hxj2_nonneg, ?_⟩
    linarith [hxj3j4_le]
  have h123_le_a : x j1 + x j2 + x j3 - 1 ≤ a := by
    dsimp [a]
    exact le_max_right _ _
  have hc_le_gap : c ≤ x j4 - x j1 + a := by
    dsimp [c]
    refine max_le_iff.mpr ⟨by linarith [horder, ha_nonneg], ?_⟩
    linarith [h123_le_a]
  have hb_nonneg : 0 ≤ b := by
    linarith
  have hbase_nonneg : 0 ≤ 1 - x j2 - x j3 - x j4 + c := by
    -- The zero-face remainder is exactly the positive part of `1 - x j2 - x j3 - x j4`.
    dsimp [c]
    by_cases hc_case : 0 ≤ x j2 + x j3 + x j4 - 1
    · rw [max_eq_right hc_case]
      nlinarith
    · have hc' : x j2 + x j3 + x j4 - 1 ≤ 0 := le_of_not_ge hc_case
      rw [max_eq_left hc']
      linarith
  -- Package the face point as a convex combination of `0`, three singletons, and three stable
  -- pairs. The last index is a dummy zero-weight term so we can reuse `Fin.sum_univ_eight`.
  refine mem_stableSetPolytope_of_exists_fintype
    (ι := Fin 8)
    (w := fun
      | 0 => 1 - x j2 - x j3 - x j4 + c
      | 1 => x j2 - c
      | 2 => x j3 - a
      | 3 => x j4 - x j1 + a - c
      | 4 => a
      | 5 => b
      | 6 => c
      | 7 => 0)
    (z := fun
      | 0 => 0
      | 1 => Pi.single j2 (1 : ℝ)
      | 2 => Pi.single j3 (1 : ℝ)
      | 3 => Pi.single j4 (1 : ℝ)
      | 4 => Pi.single j1 (1 : ℝ) + Pi.single j3 1
      | 5 => Pi.single j1 (1 : ℝ) + Pi.single j4 1
      | 6 => Pi.single j2 (1 : ℝ) + Pi.single j4 1
      | 7 => 0)
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hbase_nonneg
    · linarith
    · linarith
    · linarith
    · exact ha_nonneg
    · exact hb_nonneg
    · exact hc_nonneg
    · positivity
  · rw [Fin.sum_univ_eight]
    ring
  · intro i
    fin_cases i
    · exact cycleZeroPoint_mem_stableSetPolytope
    · convert single_mem_stableSetPolytope (cycleGraph 5) j2 using 1
      ext i
      by_cases hi : i = j2 <;> simp [hi]
    · convert single_mem_stableSetPolytope (cycleGraph 5) j3 using 1
      ext i
      by_cases hi : i = j3 <;> simp [hi]
    · convert single_mem_stableSetPolytope (cycleGraph 5) j4 using 1
      ext i
      by_cases hi : i = j4 <;> simp [hi]
    · simpa [j2, j3] using cycleTwoStepPairPoint_mem_stableSetPolytope j1
    · simpa [j2, j3, j4] using cycleThreeStepPairPoint_mem_stableSetPolytope j1
    · simpa [j3, j4] using cycleTwoStepPairPoint_mem_stableSetPolytope j2
    · exact cycleZeroPoint_mem_stableSetPolytope
  · -- The barycentric formula recovers each coordinate of `x`.
    ext i
    have hj1_ne_j : j1 ≠ j := by
      dsimp [j1]
      fin_cases j <;> decide
    have hj2_ne_j : j2 ≠ j := by
      dsimp [j1, j2]
      fin_cases j <;> decide
    have hj3_ne_j : j3 ≠ j := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj4_ne_j : j4 ≠ j := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj1_ne_j2 : j1 ≠ j2 := by
      dsimp [j1, j2]
      fin_cases j <;> decide
    have hj1_ne_j3 : j1 ≠ j3 := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj1_ne_j4 : j1 ≠ j4 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj2_ne_j3 : j2 ≠ j3 := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj2_ne_j4 : j2 ≠ j4 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj3_ne_j4 : j3 ≠ j4 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hi_cases : i = j ∨ i = j1 ∨ i = j2 ∨ i = j3 ∨ i = j4 := by
      fin_cases i <;> fin_cases j <;> simp [j1, j2, j3, j4]
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl
    · rw [Fin.sum_univ_eight]
      simpa [hj1_ne_j, hj2_ne_j, hj3_ne_j, hj4_ne_j] using hxj.symm
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j2, hj1_ne_j3, hj1_ne_j4]
      dsimp [b]
      ring
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j2, hj2_ne_j3, hj2_ne_j4]
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j3, hj2_ne_j3, hj3_ne_j4, b]
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j4, hj2_ne_j4, hj3_ne_j4]
      dsimp [b]
      ring

/-- A point of the five-cycle fractional relaxation with `x j = 0` belongs to the
stable-set polytope when the predecessor's coordinate is at most the successor's. -/
private lemma fracFaceAtZero_of_rightEndpointLeLeftEndpoint
    {j : Fin 5} {x : Fin 5 → ℝ}
    (hx : x ∈ FRAC(cycleGraph 5)) (hxj : x j = 0)
    (horder :
      x (finRotate 5 (finRotate 5 (finRotate 5 (finRotate 5 j)))) ≤ x (finRotate 5 j)) :
    x ∈ stableSetPolytope (cycleGraph 5) := by
  -- Use the endpoint order `x j4 ≤ x j1` and all three stable pairs of the path.
  rw [mem_fractional_stable_set_polytope_iff] at hx
  rcases hx with ⟨hx_box, hx_edge⟩
  let j1 : Fin 5 := finRotate 5 j
  let j2 : Fin 5 := finRotate 5 j1
  let j3 : Fin 5 := finRotate 5 j2
  let j4 : Fin 5 := finRotate 5 j3
  have hj1j2 : (cycleGraph 5).Adj j1 j2 := by
    dsimp [j2]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j1
  have hj2j3 : (cycleGraph 5).Adj j2 j3 := by
    dsimp [j3]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j2
  have hj3j4 : (cycleGraph 5).Adj j3 j4 := by
    dsimp [j4]
    exact cycleGraph_adj_finRotate (by decide : 3 ≤ 5) j3
  have hxj1_nonneg : 0 ≤ x j1 := (hx_box j1).1
  have hxj2_nonneg : 0 ≤ x j2 := (hx_box j2).1
  have hxj3_nonneg : 0 ≤ x j3 := (hx_box j3).1
  have hxj4_nonneg : 0 ≤ x j4 := (hx_box j4).1
  have hxj1j2_le : x j1 + x j2 ≤ 1 := hx_edge hj1j2
  have hxj2j3_le : x j2 + x j3 ≤ 1 := hx_edge hj2j3
  have hxj3j4_le : x j3 + x j4 ≤ 1 := hx_edge hj3j4
  let a : ℝ := max 0 (x j2 + x j3 + x j4 - 1)
  let b : ℝ := x j4 - a
  let c : ℝ := max 0 (x j1 + x j2 + x j3 - 1)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact le_max_left _ _
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact le_max_left _ _
  have ha_le_j4 : a ≤ x j4 := by
    dsimp [a]
    refine max_le_iff.mpr ⟨hxj4_nonneg, ?_⟩
    linarith [hxj2j3_le]
  have ha_le_j2 : a ≤ x j2 := by
    dsimp [a]
    refine max_le_iff.mpr ⟨hxj2_nonneg, ?_⟩
    linarith [hxj3j4_le]
  have hc_le_j3 : c ≤ x j3 := by
    dsimp [c]
    refine max_le_iff.mpr ⟨hxj3_nonneg, ?_⟩
    linarith [hxj1j2_le]
  have h234_le_a : x j2 + x j3 + x j4 - 1 ≤ a := by
    dsimp [a]
    exact le_max_right _ _
  have hc_le_gap : c ≤ x j1 - x j4 + a := by
    dsimp [c]
    refine max_le_iff.mpr ⟨by linarith [horder, ha_nonneg], ?_⟩
    linarith [h234_le_a]
  have hb_nonneg : 0 ≤ b := by
    linarith
  have hbase_nonneg : 0 ≤ 1 - x j1 - x j2 - x j3 + c := by
    -- The remaining zero-face weight is the positive part of `1 - x j1 - x j2 - x j3`.
    dsimp [c]
    by_cases hc_case : 0 ≤ x j1 + x j2 + x j3 - 1
    · rw [max_eq_right hc_case]
      nlinarith
    · have hc' : x j1 + x j2 + x j3 - 1 ≤ 0 := le_of_not_ge hc_case
      rw [max_eq_left hc']
      linarith
  -- The symmetric branch uses the same three stable pairs, but centered at the other endpoint.
  refine mem_stableSetPolytope_of_exists_fintype
    (ι := Fin 8)
    (w := fun
      | 0 => 1 - x j1 - x j2 - x j3 + c
      | 1 => x j1 - x j4 + a - c
      | 2 => x j2 - a
      | 3 => x j3 - c
      | 4 => a
      | 5 => b
      | 6 => c
      | 7 => 0)
    (z := fun
      | 0 => 0
      | 1 => Pi.single j1 (1 : ℝ)
      | 2 => Pi.single j2 (1 : ℝ)
      | 3 => Pi.single j3 (1 : ℝ)
      | 4 => Pi.single j2 (1 : ℝ) + Pi.single j4 1
      | 5 => Pi.single j1 (1 : ℝ) + Pi.single j4 1
      | 6 => Pi.single j1 (1 : ℝ) + Pi.single j3 1
      | 7 => 0)
    ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hbase_nonneg
    · linarith
    · linarith
    · linarith
    · exact ha_nonneg
    · exact hb_nonneg
    · exact hc_nonneg
    · positivity
  · rw [Fin.sum_univ_eight]
    ring
  · intro i
    fin_cases i
    · exact cycleZeroPoint_mem_stableSetPolytope
    · convert single_mem_stableSetPolytope (cycleGraph 5) j1 using 1
      ext i
      by_cases hi : i = j1 <;> simp [hi]
    · convert single_mem_stableSetPolytope (cycleGraph 5) j2 using 1
      ext i
      by_cases hi : i = j2 <;> simp [hi]
    · convert single_mem_stableSetPolytope (cycleGraph 5) j3 using 1
      ext i
      by_cases hi : i = j3 <;> simp [hi]
    · simpa [j3, j4] using cycleTwoStepPairPoint_mem_stableSetPolytope j2
    · simpa [j2, j3, j4] using cycleThreeStepPairPoint_mem_stableSetPolytope j1
    · simpa [j2, j3] using cycleTwoStepPairPoint_mem_stableSetPolytope j1
    · exact cycleZeroPoint_mem_stableSetPolytope
  · -- The symmetric barycentric formula again matches the original coordinates.
    ext i
    have hj1_ne_j : j1 ≠ j := by
      dsimp [j1]
      fin_cases j <;> decide
    have hj2_ne_j : j2 ≠ j := by
      dsimp [j1, j2]
      fin_cases j <;> decide
    have hj3_ne_j : j3 ≠ j := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj4_ne_j : j4 ≠ j := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj1_ne_j2 : j1 ≠ j2 := by
      dsimp [j1, j2]
      fin_cases j <;> decide
    have hj1_ne_j3 : j1 ≠ j3 := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj1_ne_j4 : j1 ≠ j4 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj2_ne_j3 : j2 ≠ j3 := by
      dsimp [j1, j2, j3]
      fin_cases j <;> decide
    have hj2_ne_j4 : j2 ≠ j4 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hj3_ne_j4 : j3 ≠ j4 := by
      dsimp [j1, j2, j3, j4]
      fin_cases j <;> decide
    have hi_cases : i = j ∨ i = j1 ∨ i = j2 ∨ i = j3 ∨ i = j4 := by
      fin_cases i <;> fin_cases j <;> simp [j1, j2, j3, j4]
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl
    · rw [Fin.sum_univ_eight]
      simpa [hj1_ne_j, hj2_ne_j, hj3_ne_j, hj4_ne_j] using hxj.symm
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j2, hj1_ne_j3, hj1_ne_j4]
      dsimp [b]
      ring
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j2, hj2_ne_j3, hj2_ne_j4]
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j3, hj2_ne_j3, hj3_ne_j4, b]
    · rw [Fin.sum_univ_eight]
      simp [hj1_ne_j4, hj2_ne_j4, hj3_ne_j4, b]

/-- A point of the five-cycle fractional relaxation with coordinate `j` equal to zero
belongs to the stable-set polytope. -/
private lemma fracFaceAtZero_subset_stableSetPolytope
    {j : Fin 5} {x : Fin 5 → ℝ}
    (hx : x ∈ FRAC(cycleGraph 5)) (hxj : x j = 0) :
    x ∈ stableSetPolytope (cycleGraph 5) := by
  let j1 : Fin 5 := finRotate 5 j
  let j2 : Fin 5 := finRotate 5 j1
  let j3 : Fin 5 := finRotate 5 j2
  let j4 : Fin 5 := finRotate 5 j3
  -- The endpoint order determines which path-face decomposition applies.
  rcases le_total (x j1) (x j4) with hleft | hright
  · exact fracFaceAtZero_of_leftEndpointLeRightEndpoint hx hxj
      (by simpa [j1, j2, j3, j4] using hleft)
  · exact fracFaceAtZero_of_rightEndpointLeLeftEndpoint hx hxj
      (by simpa [j1, j2, j3, j4] using hright)

/-- Every five-cycle stable-set indicator belongs to the coordinate lift-and-project hull
of the fractional relaxation at coordinate `j`. -/
private lemma stableSetIndicator_mem_coordinateLiftProjectHull
    (j : Fin 5) {s : Finset (Fin 5)} (hs : (cycleGraph 5).IsIndepSet s) :
    stableSetIndicator s ∈ coordinate_lift_project_hull (FRAC(cycleGraph 5)) j := by
  -- Place the indicator in the `x j = 0` or `x j = 1` face according to membership of `j`.
  rw [coordinate_lift_project_hull_def]
  apply subset_convexHull
  by_cases hj : j ∈ s
  · right
    refine ⟨stableSetIndicator_mem_fractionalStableSetPolytope hs, ?_⟩
    simp [stableSetIndicator, hj]
  · left
    refine ⟨stableSetIndicator_mem_fractionalStableSetPolytope hs, ?_⟩
    simp [stableSetIndicator, hj]

/-- The five-cycle stable-set polytope is a strict subset of its theta body. -/
theorem stableSetPolytope_ssubset_theta_body :
    stableSetPolytope (cycleGraph 5) ⊂ theta_body (cycleGraph 5) := by
  -- Combine the inclusion `STAB ⊆ TH` with the explicit `1 / √5` witness outside `STAB`.
  rw [Set.ssubset_def]
  refine ⟨stableSetPolytope_subset_theta_body (G := cycleGraph 5), ?_⟩
  intro hsubset
  exact constantInvSqrtFive_not_mem_stableSetPolytope
    (hsubset constantInvSqrtFive_mem_thetaBody)

/-- The theta body of the five-cycle is a strict subset of its clique relaxation. -/
theorem theta_body_ssubset_clique_relaxation :
    theta_body (cycleGraph 5) ⊂ K(cycleGraph 5) := by
  rw [Set.ssubset_def]
  -- The half-point lies in `K(cycleGraph 5)` but the odd-cycle PSD argument excludes it from `theta_body (cycleGraph 5)`.
  refine ⟨theta_body_subset_clique_relaxation (G := cycleGraph 5), ?_⟩
  intro hsubset
  exact halfPoint_not_mem_thetaBody (hsubset halfPoint_mem_clique_relaxation)

/-- At every vertex of the five-cycle, the coordinate lift-and-project hull of the
fractional relaxation equals the stable-set polytope. -/
theorem coordinate_hull_eq_stableSetPolytope
    (j : Fin 5) :
    coordinate_lift_project_hull (FRAC(cycleGraph 5)) j = stableSetPolytope (cycleGraph 5) := by
  -- Combine the two coordinate-face inclusions, then recover `stableSetPolytope (cycleGraph 5)` from its stable vertices.
  apply Set.Subset.antisymm
  · intro x hx
    rw [coordinate_lift_project_hull_def] at hx
    exact convexHull_min
      (by
        intro y hy
        rcases hy with ⟨hyFrac, hy0⟩ | ⟨hyFrac, hy1⟩
        · exact fracFaceAtZero_subset_stableSetPolytope hyFrac hy0
        · exact fracFaceAtOne_subset_stableSetPolytope hyFrac hy1)
      convex_stableSetPolytope hx
  · intro x hx
    rw [stableSetPolytope_eq_convexHull] at hx
    have hsubset :
        stableSetVertices (cycleGraph 5) ⊆ coordinate_lift_project_hull (FRAC(cycleGraph 5)) j := by
      intro y hy
      rw [mem_stableSetVertices_iff] at hy
      rcases hy with ⟨s, hs, rfl⟩
      exact stableSetIndicator_mem_coordinateLiftProjectHull j hs
    have hconv :
        Convex ℝ (coordinate_lift_project_hull (FRAC(cycleGraph 5)) j) := by
      rw [coordinate_lift_project_hull_def]
      exact convex_convexHull ℝ _
    exact convexHull_min hsubset hconv hx

/-- One semidefinite Lovász–Schrijver step on the five-cycle fractional relaxation
is contained in the stable-set polytope. -/
private lemma lovaszSchrijverNPlus_subset_stableSetPolytope :
    N₊(FRAC(cycleGraph 5)) ⊆ stableSetPolytope (cycleGraph 5) := by
  -- Factor `N₊` through `N`, then through the coordinate lift-and-project hull at `j = 0`.
  have hFracBox : FRAC(cycleGraph 5) ⊆ prefix_unit_box (Nat.le_refl 5) := by
    intro x hx
    rw [mem_prefix_unit_box_iff]
    rw [mem_fractional_stable_set_polytope_iff] at hx
    exact hx.1
  intro x hx
  have hxN : x ∈ N(FRAC(cycleGraph 5)) := lovasz_schrijver_N_plus_subset_N (FRAC(cycleGraph 5)) hx
  have hxCoord : x ∈ coordinate_lift_project_hull (FRAC(cycleGraph 5)) 0 :=
    lovasz_schrijver_N_subset_coordinate_lift_project_hull (P := FRAC(cycleGraph 5)) hFracBox 0 hxN
  rw [coordinate_hull_eq_stableSetPolytope 0] at hxCoord
  exact hxCoord

/-- One semidefinite Lovász–Schrijver step on the five-cycle fractional relaxation
is a strict subset of the theta body. -/
theorem lovasz_schrijver_N_plus_ssubset_theta_body :
    N₊(FRAC(cycleGraph 5)) ⊂ theta_body (cycleGraph 5) := by
  -- The lift is contained in the stable-set polytope, which excludes the theta-body point
  -- with all coordinates equal to `1 / √5`.
  rw [Set.ssubset_def]
  refine ⟨Set.Subset.trans lovaszSchrijverNPlus_subset_stableSetPolytope
    (stableSetPolytope_subset_theta_body (G := cycleGraph 5)), ?_⟩
  intro hsubset
  have hmemNplus : constantInvSqrtFive ∈ N₊(FRAC(cycleGraph 5)) :=
    hsubset constantInvSqrtFive_mem_thetaBody
  exact constantInvSqrtFive_not_mem_stableSetPolytope
    (lovaszSchrijverNPlus_subset_stableSetPolytope hmemNplus)

end

end SimpleGraph.CycleFive
