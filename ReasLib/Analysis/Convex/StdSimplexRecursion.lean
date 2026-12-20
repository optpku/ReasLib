/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import ReasLib.Analysis.Convex.FiniteCombination
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Simplex weights for successive vertex updates

`simplex_vertex_weight_recursion` updates a weight vector by taking an affine
combination with a coordinate vertex. Stepsizes in `[0, 1]` preserve simplex
membership, and the resulting weights represent iterates that take the same
steps toward a prescribed family of vertices.

Each weight is bounded below by its initial value times the product of the
retained fractions. With positive initial weights and summable stepsizes
in `[0, 1)`, there is a subsequential limit with positive coordinates. If the
convex hull of the vertices has nonempty interior, convergence of the weighted
iterates to its frontier therefore forces the stepsizes to be nonsummable.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 13.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

section

variable {l : ℕ}
variable {lam : ℕ → ℝ} {i : ℕ → Fin l} {v0 : standardSimplex ℝ (Fin l)}

/-- The vertex-weight recursion starts at `w0` and updates each coordinate by the convex
combination of its previous value and the chosen coordinate vertex. -/
def simplex_vertex_weight_recursion
    (lam : ℕ → ℝ) (i : ℕ → Fin l) (w0 : Fin l → ℝ) : ℕ → Fin l → ℝ :=
  Nat.rec w0 fun k wk j ↦
    (1 - lam k) * wk j + lam k * if j = i k then 1 else 0

/-- The vertex-weight recursion preserves membership in the standard simplex when every
stepsize lies in the interval `[0, 1]`. -/
lemma simplex_vertex_weight_recursion_mem_stdSimplex
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_le_one : ∀ k, lam k ≤ 1) :
    ∀ k, simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k ∈ standardSimplex ℝ (Fin l)
  | 0 => by
      -- The recursion starts from the initial simplex point.
      change (v0 : Fin l → ℝ) ∈ standardSimplex ℝ (Fin l)
      exact v0.property
  | k + 1 => by
      have hk := simplex_vertex_weight_recursion_mem_stdSimplex h_nonneg h_le_one k
      refine ⟨?_, ?_⟩
      · -- Each coordinate stays nonnegative because the update is a convex combination of
        -- nonnegative coordinates and the chosen simplex vertex.
        intro j
        have hindicator_nonneg : 0 ≤ if j = i k then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        have hw_nonneg : 0 ≤ simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j := hk.1 j
        simpa [simplex_vertex_weight_recursion] using
          add_nonneg
            (mul_nonneg (sub_nonneg.mpr (h_le_one k)) hw_nonneg)
            (mul_nonneg (h_nonneg k) hindicator_nonneg)
      · -- The updated coordinates still sum to one because the coefficients form a convex
        -- combination of the previous simplex point and the selected simplex vertex.
        have hindicator_sum :
            (∑ j : Fin l, (if j = i k then (1 : ℝ) else 0)) = 1 := by
          simp
        calc
          ∑ j : Fin l, simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) (k + 1) j
              = ∑ j : Fin l,
                  ((1 - lam k) * simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j +
                    lam k * if j = i k then 1 else 0) := by
                  simp [simplex_vertex_weight_recursion]
          _ = ∑ j : Fin l, ((1 - lam k) * simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j) +
                ∑ j : Fin l, (lam k * if j = i k then 1 else 0) := by
                rw [Finset.sum_add_distrib]
          _ = (1 - lam k) * ∑ j : Fin l, simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j +
                lam k * ∑ j : Fin l, (if j = i k then 1 else 0) := by
                rw [Finset.mul_sum, Finset.mul_sum]
          _ = (1 - lam k) * 1 + lam k * 1 := by
                rw [hk.2, hindicator_sum]
          _ = 1 := by
                ring

/-- Each coordinate of the vertex-weight recursion is at least its initial value multiplied
by the finite product of the complementary stepsizes. -/
lemma simplex_vertex_weight_recursion_prod_lower_bound
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_le_one : ∀ k, lam k ≤ 1) :
    ∀ k j, (∏ n ∈ Finset.range k, (1 - lam n)) * v0 j ≤
      simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j
  | 0, j => by
      -- The empty product is `1`, so the recursion starts at equality.
      simp [simplex_vertex_weight_recursion]
  | k + 1, j => by
      have hk := simplex_vertex_weight_recursion_prod_lower_bound h_nonneg h_le_one k j
      have hindicator_nonneg :
          0 ≤ lam k * if j = i k then (1 : ℝ) else 0 := by
        have : 0 ≤ if j = i k then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        exact mul_nonneg (h_nonneg k) this
      calc
        (∏ n ∈ Finset.range (k + 1), (1 - lam n)) * v0 j
            = ((∏ n ∈ Finset.range k, (1 - lam n)) * (1 - lam k)) * v0 j := by
                simp [Finset.prod_range_succ]
        _ = (1 - lam k) * ((∏ n ∈ Finset.range k, (1 - lam n)) * v0 j) := by
              ring
        _ ≤ (1 - lam k) * simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j := by
              exact mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (h_le_one k))
        _ ≤ (1 - lam k) * simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j +
              lam k * if j = i k then 1 else 0 := by
              exact le_add_of_nonneg_right hindicator_nonneg
        _ = simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) (k + 1) j := by
              simp [simplex_vertex_weight_recursion]

/-- For nonnegative summable stepsizes strictly below one, all coordinates of the
vertex-weight recursion are bounded below by one positive multiple of their initial values. -/
lemma simplex_vertex_weight_recursion_lower_bound_of_summable
    (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_lt_one : ∀ k, lam k < 1)
    (hs : Summable lam) :
    ∃ δ > 0, ∀ k j, δ * v0 j ≤ simplex_vertex_weight_recursion lam i (v0 : Fin l → ℝ) k j := by
  let p : ℕ → ℝ := fun k ↦ ∏ n ∈ Finset.range k, (1 - lam n)
  have hp_pos : ∀ k, 0 < p k := by
    -- Every complementary product is positive because each factor lies in `(0, 1]`.
    intro k
    dsimp [p]
    refine Finset.prod_pos ?_
    intro n hn
    exact sub_pos.mpr (h_lt_one n)
  have hp_tendsto :
      Filter.Tendsto p Filter.atTop (nhds (∏' n, (1 - lam n))) := by
    have hmul : Multipliable (fun n : ℕ ↦ 1 - lam n) := by
      simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
    -- The canonical partial products converge to the infinite product.
    simpa [p] using hmul.tendsto_prod_tprod_nat
  have htprod_nonneg : 0 ≤ ∏' n, (1 - lam n) := by
    -- Nonnegativity of the finite complementary products passes to the infinite-product limit.
    refine isClosed_Ici.mem_of_tendsto hp_tendsto ?_
    exact Filter.Eventually.of_forall fun k ↦ by
      dsimp [p]
      exact Finset.prod_nonneg fun n hn ↦ sub_nonneg.mpr (h_lt_one n).le
  have htprod_ne_zero :
      ∏' n, (1 - lam n) ≠ 0 := by
    have h_norm_summable : Summable (fun n ↦ ‖-lam n‖) := by
      simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg, h_nonneg] using hs
    have h_nonzero : ∀ n, 1 + -lam n ≠ 0 := by
      intro n
      linarith [h_lt_one n]
    simpa only [sub_eq_add_neg] using
      (tprod_one_add_ne_zero_of_summable (f := fun n ↦ -lam n) h_nonzero h_norm_summable)
  have htprod_pos : 0 < ∏' n, (1 - lam n) := by
    exact lt_of_le_of_ne htprod_nonneg htprod_ne_zero.symm
  have hp_eventually :
      ∀ᶠ k : ℕ in Filter.atTop, (∏' n, (1 - lam n)) / 2 < p k := by
    -- A positive infinite-product limit forces the tail complementary products to stay
    -- uniformly positive.
    have hhalf_lt : (∏' n, (1 - lam n)) / 2 < ∏' n, (1 - lam n) := by
      nlinarith
    exact hp_tendsto.eventually (Ioi_mem_nhds hhalf_lt)
  rcases Filter.eventually_atTop.mp hp_eventually with ⟨N, hN⟩
  let δ : ℝ :=
    min ((∏' n, (1 - lam n)) / 2)
      (Finset.inf' (Finset.range (N + 1)) (by simp) p)
  have hδ_pos : 0 < δ := by
    -- The minimum of the positive tail bound and the finitely many initial products is positive.
    refine lt_min ?_ ?_
    · nlinarith
    · exact (Finset.lt_inf'_iff (by simp)).2 fun k hk ↦ hp_pos k
  refine ⟨δ, hδ_pos, ?_⟩
  intro k j
  have hδ_le_p : δ ≤ p k := by
    by_cases hk : k ≤ N
    · exact le_trans (min_le_right _ _) (Finset.inf'_le _ (by simpa using hk))
    · have hNk : N ≤ k := Nat.le_of_not_ge hk
      exact le_trans (min_le_left _ _) (le_of_lt (hN k hNk))
  have hv0_nonneg : 0 ≤ v0 j := standardSimplex.zero_le v0 j
  exact le_trans
    (mul_le_mul_of_nonneg_right hδ_le_p hv0_nonneg)
    (simplex_vertex_weight_recursion_prod_lower_bound h_nonneg (fun k ↦ (h_lt_one k).le) k j)

end

namespace ReasLib.Analysis.Convex

/-- If `x` starts at the weighted sum with coefficients `w0` and each step moves by
the affine update toward vertex `a (i k)` with stepsize `lam k`, then every iterate
is the weighted sum with coefficients from the corresponding vertex-weight recursion. -/
theorem eq_weightedSum_of_vertex_updates
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {l : ℕ}
    (a : Fin l → E) (lam : ℕ → ℝ) (i : ℕ → Fin l) (w0 : Fin l → ℝ) (x : ℕ → E)
    (hzero : x 0 = ∑ j, w0 j • a j)
    (hstep : ∀ k, x (k + 1) = (1 - lam k) • x k + lam k • a (i k)) :
    ∀ k, x k = ∑ j, simplex_vertex_weight_recursion lam i w0 k j • a j := by
  intro k
  induction k with
  | zero => exact hzero
  | succ k hk =>
    calc
      x (k + 1) = (1 - lam k) • x k + lam k • a (i k) := hstep k
      _ = (∑ j, ((1 - lam k) * simplex_vertex_weight_recursion lam i w0 k j) • a j) +
          lam k • a (i k) := by
            rw [hk, Finset.smul_sum]
            simp only [smul_smul]
      _ = (∑ j, ((1 - lam k) * simplex_vertex_weight_recursion lam i w0 k j) • a j) +
          ∑ j, (lam k * if j = i k then 1 else 0) • a j := by
            congr 1
            simp [mul_ite, ite_smul]
      _ = ∑ j, simplex_vertex_weight_recursion lam i w0 (k + 1) j • a j := by
            simp only [simplex_vertex_weight_recursion, add_smul, Finset.sum_add_distrib]

/-- With strictly positive initial simplex coordinates and summable stepsizes in `[0, 1)`,
the vertex-weight recursion has a subsequence converging in the coordinate space to a
simplex point with strictly positive coordinates. -/
theorem simplexVertexWeightRecursion_exists_pos_limit_of_summable
    {l : ℕ} (lam : ℕ → ℝ) (i : ℕ → Fin l) (v0 : standardSimplex ℝ (Fin l))
    (hv0_pos : ∀ j, 0 < v0 j) (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_lt_one : ∀ k, lam k < 1) (hs : Summable lam) :
    ∃ wBar : standardSimplex ℝ (Fin l), ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧
      Tendsto (fun m ↦ simplex_vertex_weight_recursion lam i v0 (ψ m)) atTop
        (nhds (wBar : Fin l → ℝ)) ∧
      (∀ j, 0 < wBar j) := by
  let u : ℕ → standardSimplex ℝ (Fin l) := fun k ↦
    ⟨simplex_vertex_weight_recursion lam i v0 k,
      simplex_vertex_weight_recursion_mem_stdSimplex (i := i) (v0 := v0)
        h_nonneg (fun k ↦ (h_lt_one k).le) k⟩
  obtain ⟨wBar, ψ, hψmono, hψtendsto⟩ := CompactSpace.tendsto_subseq u
  have hval_tendsto :
      Tendsto (fun m ↦ simplex_vertex_weight_recursion lam i v0 (ψ m)) atTop
        (nhds (wBar : Fin l → ℝ)) :=
    (continuous_subtype_val.tendsto wBar).comp hψtendsto
  obtain ⟨δ, hδ_pos, hδbound⟩ :=
    simplex_vertex_weight_recursion_lower_bound_of_summable (i := i) (v0 := v0)
      h_nonneg h_lt_one hs
  refine ⟨wBar, ψ, hψmono, hval_tendsto, fun j ↦ ?_⟩
  have hcoord_tendsto :
      Tendsto (fun m ↦ simplex_vertex_weight_recursion lam i v0 (ψ m) j) atTop
        (nhds (wBar j)) :=
    ((continuous_apply j).tendsto (wBar : Fin l → ℝ)).comp hval_tendsto
  -- The uniform lower bound survives the limit because the upper ray is closed.
  have hwBar_ge : δ * v0 j ≤ wBar j :=
    isClosed_Ici.mem_of_tendsto hcoord_tendsto
      (Eventually.of_forall fun m ↦ hδbound (ψ m) j)
  exact (mul_pos hδ_pos (hv0_pos j)).trans_le hwBar_ge

/-- For a finite vertex family whose convex hull has nonempty interior, convergence of the
recursively weighted vertex sums to a point on the hull's frontier forces the stepsizes to be
nonsummable, provided they lie in `[0, 1)` and the initial simplex coordinates are positive. -/
theorem simplexVertexWeightRecursion_not_summable_of_frontier_limit
    {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (lam : ℕ → ℝ) (i : ℕ → Fin l) (v0 : standardSimplex ℝ (Fin l)) (a : Fin l → E)
    (hv0_pos : ∀ j, 0 < v0 j) (h_nonneg : ∀ k, 0 ≤ lam k)
    (h_lt_one : ∀ k, lam k < 1) {z : E}
    (hinterior : (interior (convexHull ℝ (Set.range a))).Nonempty)
    (hfrontier : z ∈ frontier (convexHull ℝ (Set.range a)))
    (hlimit : Tendsto (fun k ↦ ∑ j, simplex_vertex_weight_recursion lam i v0 k j • a j)
      atTop (nhds z)) :
    ¬ Summable lam := by
  intro hs
  obtain ⟨wBar, ψ, hψmono, hψtendsto, hwBar_pos⟩ :=
    simplexVertexWeightRecursion_exists_pos_limit_of_summable
      lam i v0 hv0_pos h_nonneg h_lt_one hs
  have hbary_cont : Continuous (fun w : Fin l → ℝ ↦ ∑ j, w j • a j) :=
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  -- The same subsequence converges to the frontier point and to the barycenter of the limit weights.
  have hz : z = ∑ j, wBar j • a j :=
    tendsto_nhds_unique (hlimit.comp hψmono.tendsto_atTop)
      ((hbary_cont.tendsto (wBar : Fin l → ℝ)).comp hψtendsto)
  have hz_interior : z ∈ interior (convexHull ℝ (Set.range a)) :=
    hz ▸ stdSimplex.sum_smul_mem_interior_convexHull_of_pos hinterior wBar.property hwBar_pos
  exact hfrontier.2 hz_interior

end ReasLib.Analysis.Convex
