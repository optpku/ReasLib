/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Instances.Matrix
public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Data.EReal.Function
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Optimization.Algorithms.ConditionalGradient.Stepsize
public import ReasLib.Optimization.Optimality.BoundarySolution
public import ReasLib.Optimization.Optimality.StrictVertexSublevel
import ReasLib.LinearAlgebra.Matrix.PosDef.LowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.OrderClosed
import ReasLib.Topology.Sequences
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Quadratic optimization over a finite convex hull

The feasible set is the convex hull of finitely many points. Minimizing
the linearized objective over the vertices gives a minimizer on the hull,
and clipping the quadratic step ratio gives exact line search on the
segment under positive directional curvature. For feasible trajectories
with the stated exact decrease law, cluster points admit a minimizing
vertex with nonnegative directional derivative. The module also derives
vertex separation and curvature lower bounds near a boundary optimizer.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

open Matrix

noncomputable section

section

variable {n l : ℕ}

/-- The convex hull of a finite family of points in a real coordinate space. -/
def polytope_quadratic_feasible_set (a : Fin l → (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range a)

/-- The quadratic objective `x ↦ (1 / 2) xᵀ Q x + bᵀ x` associated to a real matrix and linear term. -/
abbrev polytope_quadratic_objective
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  quadratic_affine_function Q b 0

/-- Evaluating the quadratic objective gives `(1 / 2) xᵀ Q x + bᵀ x`. -/
@[simp] theorem polytope_quadratic_objective_apply
    (Q : Matrix (Fin n) (Fin n) ℝ) (b x : (Fin n → ℝ)) :
    polytope_quadratic_objective Q b x =
      (1 / 2 : ℝ) * dotProduct x (Q *ᵥ x) + dotProduct b x := by
  simp [polytope_quadratic_objective]

/-- The extended-real quadratic objective restricted to the convex hull of a finite family,
with value `⊤` outside that hull. -/
abbrev polytope_quadratic_problem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) : (Fin n → ℝ) → EReal :=
  constrained_problem_objective
    (polytope_quadratic_objective Q b).toEReal
    (polytope_quadratic_feasible_set a)

/-- On the finite convex hull, the constrained quadratic objective equals the real quadratic
objective coerced to the extended reals. -/
@[simp] theorem polytope_quadratic_problem_of_mem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) {x : (Fin n → ℝ)}
    (hx : x ∈ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = polytope_quadratic_objective Q b x := by
  simpa [polytope_quadratic_problem] using
    constrained_problem_objective_of_mem (polytope_quadratic_objective Q b).toEReal hx

/-- Outside the finite convex hull, the constrained quadratic objective takes the value `⊤`. -/
@[simp] theorem polytope_quadratic_problem_of_not_mem
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) {x : (Fin n → ℝ)}
    (hx : x ∉ polytope_quadratic_feasible_set a) :
    polytope_quadratic_problem Q b a x = ⊤ := by
  simpa [polytope_quadratic_problem] using
    constrained_problem_objective_of_not_mem (polytope_quadratic_objective Q b).toEReal hx

/-- The extended-real optimal value of a quadratic objective on a finite convex hull, defined
as the infimum of the range of its constrained objective. -/
def polytope_quadratic_optimal_value
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) : EReal :=
  sInf (Set.range (polytope_quadratic_problem Q b a))

/-- The optimal value equals the extended-real infimum of the range of the constrained
quadratic objective. -/
theorem polytope_quadratic_optimal_value_eq_sInf
    (Q : Matrix (Fin n) (Fin n) ℝ) (b : (Fin n → ℝ)) (a : Fin l → (Fin n → ℝ)) :
    polytope_quadratic_optimal_value Q b a =
      sInf (Set.range (polytope_quadratic_problem Q b a)) :=
  rfl


/-- Every vertex `a_i` belongs to the feasible polytope `Ω = conv{a₁, …, a_l}`. -/
theorem polytope_quadratic_vertex_mem_feasible_set
    (a : Fin l → (Fin n → ℝ)) (i : Fin l) :
    a i ∈ polytope_quadratic_feasible_set a := by
  exact subset_convexHull ℝ (Set.range a) ⟨i, rfl⟩


-- Proof sketch: a linear functional attains the same minimum on a convex hull as on the
-- generating vertices. Therefore a minimizing vertex index produces a canonical `IsMinOn`
-- witness for the linearized subproblem over `Ω`.
/-- A minimizing vertex index in the quadratic model yields a canonical minimizer of the linearized
objective over the full feasible polytope `Ω = conv{a₁, …, a_l}`. -/
theorem polytope_quadratic_linearized_isMinOn_feasible_set_of_mem_vertex_argmin
    {Q : Matrix (Fin n) (Fin n) ℝ} {b : (Fin n → ℝ)} {a : Fin l → (Fin n → ℝ)} {xk : (Fin n → ℝ)} {i : Fin l}
    (hi :
      i ∈ unconstrained_problem_solutions
        (fun i : Fin l ↦ dotProduct (a i) (Q *ᵥ xk + b))) :
    IsMinOn (fun y ↦ dotProduct y (Q *ᵥ xk + b)) (polytope_quadratic_feasible_set a) (a i) :=
  by
    -- Rewrite the discrete argmin certificate into pointwise bounds on every vertex.
    rw [isMinOn_iff]
    intro y hy
    let g : (Fin n → ℝ) := Q *ᵥ xk + b
    have hi' := mem_unconstrained_problem_solutions_iff_forall_le.mp hi
    have hverts : ∀ j : Fin l, dotProduct (a i) g ≤ dotProduct (a j) g := by
      intro j
      simpa [g] using hi' j
    have hlin : IsLinearMap ℝ (fun z : (Fin n → ℝ) ↦ dotProduct z g) := by
      refine ⟨?_, ?_⟩
      · intro u v
        simp
      · intro c u
        simp
    -- The supporting halfspace is convex and contains every generating vertex, hence the hull.
    have hsubset :
        polytope_quadratic_feasible_set a ⊆ {z : (Fin n → ℝ) | dotProduct (a i) g ≤ dotProduct z g} := by
      refine convexHull_min ?_ (convex_halfSpace_ge hlin (dotProduct (a i) g))
      intro z hz
      rcases hz with ⟨j, rfl⟩
      simpa [g] using hverts j
    exact hsubset hy


private lemma positiveDefinite_dotProduct_mulVec_swap
    {Q : positiveDefiniteMatrices n} (x y : (Fin n → ℝ)) :
    dotProduct x (Q *ᵥ y) = dotProduct y (Q *ᵥ x) := by
  calc
    dotProduct x (Q *ᵥ y) = dotProduct (Q *ᵥ x) y :=
      dotProduct_mulVec_swap_of_isHermitian Q Q.2.isHermitian x y
    _ = dotProduct y (Q *ᵥ x) := by rw [dotProduct_comm]

/-- the quadratic objective restricts to a scalar quadratic along every
line through a point. -/
lemma polytope_quadratic_objective_add_smul_direction_eq
    {Q : positiveDefiniteMatrices n} {b x d : (Fin n → ℝ)} {t : ℝ} :
    polytope_quadratic_objective Q b (x + t • d) =
      polytope_quadratic_objective Q b x +
        t * dotProduct d (Q *ᵥ x + b) +
        ((t ^ (2 : ℕ)) / 2) * dotProduct d (Q *ᵥ d) := by
  have hquad :
      dotProduct (x + t • d) (Q *ᵥ (x + t • d)) =
        dotProduct x (Q *ᵥ x) +
          2 * t * dotProduct d (Q *ᵥ x) +
          t ^ (2 : ℕ) * dotProduct d (Q *ᵥ d) := by
    -- Expand the quadratic term and identify the two mixed terms via symmetry of `Q`.
    calc
      dotProduct (x + t • d) (Q *ᵥ (x + t • d))
          = dotProduct (x + t • d) (Q *ᵥ x + t • (Q *ᵥ d)) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = dotProduct (x + t • d) (Q *ᵥ x) + dotProduct (x + t • d) (t • (Q *ᵥ d)) := by
            rw [dotProduct_add]
      _ = dotProduct x (Q *ᵥ x) + dotProduct (t • d) (Q *ᵥ x) +
            dotProduct (x + t • d) (t • (Q *ᵥ d)) := by
            rw [add_dotProduct]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            dotProduct (x + t • d) (t • (Q *ᵥ d)) := by
            simp [smul_eq_mul]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            t * dotProduct (x + t • d) (Q *ᵥ d) := by
            simp [smul_eq_mul]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            t * (dotProduct x (Q *ᵥ d) + dotProduct (t • d) (Q *ᵥ d)) := by
            rw [add_dotProduct]
      _ = dotProduct x (Q *ᵥ x) + t * dotProduct d (Q *ᵥ x) +
            t * (dotProduct d (Q *ᵥ x) + t * dotProduct d (Q *ᵥ d)) := by
            simp [positiveDefinite_dotProduct_mulVec_swap, smul_eq_mul]
      _ = dotProduct x (Q *ᵥ x) +
            2 * t * dotProduct d (Q *ᵥ x) +
            t ^ (2 : ℕ) * dotProduct d (Q *ᵥ d) := by
            ring
  have hlin :
      dotProduct b (x + t • d) = dotProduct b x + t * dotProduct d b := by
    -- The affine term is linear along the same line.
    rw [dotProduct_add]
    simp [dotProduct_comm, smul_eq_mul]
  -- Combine the quadratic and affine expansions into the displayed scalar quadratic.
  rw [polytope_quadratic_objective_apply, polytope_quadratic_objective_apply, hquad, hlin]
  simp only [dotProduct_add, dotProduct_comm]
  ring


/-- clipping the exact quadratic ratio to `[0, 1]` minimizes the
scalar quadratic restriction on the unit interval. -/
lemma clipped_quadratic_ratio_isMinOn_unit_interval
    {α κ : ℝ} (hκ : 0 < κ) (hratio : 0 ≤ -α / κ) :
    IsMinOn (fun t : ℝ ↦ t * α + ((t ^ (2 : ℕ)) / 2) * κ)
      (Set.Icc (0 : ℝ) 1) (min (-α / κ) 1) := by
  rw [isMinOn_iff]
  intro t ht
  let r : ℝ := -α / κ
  have hr_nonneg : 0 ≤ r := by
    simpa [r] using hratio
  have hquad_rewrite (u : ℝ) :
      u * α + ((u ^ (2 : ℕ)) / 2) * κ =
        ((κ / 2) * (u - r) ^ (2 : ℕ)) - (κ / 2) * r ^ (2 : ℕ) := by
    -- Complete the square around the unconstrained minimizer `r = -α / κ`.
    dsimp [r]
    field_simp [hκ.ne']
    ring
  by_cases hr_le_one : r ≤ 1
  · -- When `r ∈ [0, 1]`, the clipped point is the true quadratic minimizer.
    rw [min_eq_left hr_le_one, hquad_rewrite, hquad_rewrite]
    have hsq : 0 ≤ (t - r) ^ (2 : ℕ) := sq_nonneg (t - r)
    have _ : 0 ≤ min r 1 := le_min hr_nonneg zero_le_one
    nlinarith [hκ]
  · -- Otherwise the interval minimizer is the right endpoint `1`.
    have hr_one_lt : 1 < r := lt_of_not_ge hr_le_one
    rw [min_eq_right (le_of_lt hr_one_lt), hquad_rewrite, hquad_rewrite]
    have ht_le_r : t ≤ r := le_trans ht.2 (le_of_lt hr_one_lt)
    have h_left : 0 ≤ r - 1 := by
      nlinarith [hr_one_lt]
    have h_right : 0 ≤ r - t := by
      nlinarith [ht_le_r]
    have hmono : r - 1 ≤ r - t := by
      nlinarith [ht.2]
    have habs : |r - 1| ≤ |r - t| := by
      rw [abs_of_nonneg h_left, abs_of_nonneg h_right]
      exact hmono
    have hsq' : (r - 1) ^ (2 : ℕ) ≤ (r - t) ^ (2 : ℕ) := (sq_le_sq).2 habs
    have hsq : (r - 1) ^ (2 : ℕ) ≤ (t - r) ^ (2 : ℕ) := by
      have hEq : (r - t) ^ (2 : ℕ) = (t - r) ^ (2 : ℕ) := by
        ring
      rwa [← hEq]
    nlinarith [hκ]

namespace PolytopeQuadratic

/-- On the segment from `x` to `p`, positive directional curvature and a nonpositive
directional derivative at `x` ensure that the quadratic minimizer clipped above at one
is an exact line-search stepsize. -/
theorem clippedRatio_mem_exactLineSearch
    {Q : positiveDefiniteMatrices n} {b x p : Fin n → ℝ}
    (hcurv : 0 < dotProduct (p - x) (Q *ᵥ (p - x)))
    (hderiv : dotProduct (p - x) (Q *ᵥ x + b) ≤ 0) :
    min (-dotProduct (p - x) (Q *ᵥ x + b) / dotProduct (p - x) (Q *ᵥ (p - x))) 1 ∈
      conditional_gradient_exact_line_search_stepsizes
        (polytope_quadratic_objective Q b).toEReal x p := by
  have hratio := div_nonneg (neg_nonneg.mpr hderiv) hcurv.le
  have hscalar := clipped_quadratic_ratio_isMinOn_unit_interval hcurv hratio
  rw [mem_conditional_gradient_exact_line_search_stepsizes_iff]
  refine ⟨⟨le_min hratio zero_le_one, min_le_right _ _⟩, ?_⟩
  rw [isMinOn_iff] at hscalar ⊢
  intro t ht
  simp only [Function.toEReal_apply, EReal.coe_le_coe_iff,
    polytope_quadratic_objective_add_smul_direction_eq (Q := Q) (b := b)]
  simpa only [add_assoc] using add_le_add_right (hscalar t ht)
    (polytope_quadratic_objective Q b x)

open Filter
open scoped Topology

/-- Every cluster point of a sequence in the feasible subtype lies in the finite convex hull
of the vertices. -/
theorem clusterPoint_mem_feasibleSet
    {a : Fin l → Fin n → ℝ} {x : ℕ → polytope_quadratic_feasible_set a}
    {xBar : Fin n → ℝ}
    (hxBar : MapClusterPt xBar atTop (fun k ↦ (x k : Fin n → ℝ))) :
    xBar ∈ convexHull ℝ (Set.range a) := by
  have hclosed : IsClosed (convexHull ℝ (Set.range a)) :=
    (Set.finite_range a).isClosed_convexHull ℝ
  exact hclosed.mem_of_mapClusterPt hxBar (Eventually.of_forall fun k ↦ (x k).property)

/-- If the same vertex minimizes the linearized quadratic objective at every point of a
convergent sequence, it also minimizes the linearization at the limit. -/
theorem mem_vertexArgmin_of_tendsto
    {Q : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} {a : Fin l → Fin n → ℝ}
    {u : ℕ → Fin n → ℝ} {xBar : Fin n → ℝ} {j : Fin l}
    (hlim : Tendsto u atTop (nhds xBar))
    (hmin : ∀ m, j ∈ unconstrained_problem_solutions
      (fun q ↦ dotProduct (a q) (Q *ᵥ u m + b))) :
    j ∈ unconstrained_problem_solutions (fun q ↦ dotProduct (a q) (Q *ᵥ xBar + b)) := by
  refine mem_unconstrained_problem_solutions_iff_forall_le.mpr fun q ↦ ?_
  have hcont (r : Fin l) : Continuous (fun y : Fin n → ℝ ↦ dotProduct (a r) (Q *ᵥ y + b)) :=
    continuous_const.dotProduct
      ((continuous_const.matrix_mulVec continuous_id).add continuous_const)
  exact le_of_tendsto_of_tendsto' (((hcont j).tendsto xBar).comp hlim)
    (((hcont q).tendsto xBar).comp hlim)
    (fun m ↦ mem_unconstrained_problem_solutions_iff_forall_le.mp (hmin m) q)

/-- Along a subsequence converging to a point with negative directional derivative toward
`a j`, the exact quadratic step law in that vertex direction forces an eventual uniform
decrease of the objective at the sampled steps. -/
theorem exists_uniform_drop_of_neg_derivative
    {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {xBar : Fin n → ℝ} {ψ : ℕ → ℕ} {j : Fin l}
    (hlim : Tendsto (fun m ↦ x (ψ m)) atTop (nhds xBar))
    (hdescent : ∀ m, dotProduct (a j - x (ψ m)) (Q *ᵥ x (ψ m) + b) < 0)
    (hstep : ∀ m,
      let d := a j - x (ψ m)
      let κ := dotProduct d (Q *ᵥ d)
      polytope_quadratic_objective Q b (x (ψ m + 1)) =
        polytope_quadratic_objective Q b (x (ψ m)) -
          (1 / 2 : ℝ) * κ * (-dotProduct d (Q *ᵥ x (ψ m) + b) / κ) ^ 2)
    (hneg : dotProduct (a j - xBar) (Q *ᵥ xBar + b) < 0) :
    ∃ c > 0, ∃ N, ∀ m ≥ N,
      polytope_quadratic_objective Q b (x (ψ m + 1)) ≤
        polytope_quadratic_objective Q b (x (ψ m)) - c := by
  let g (y : Fin n → ℝ) := dotProduct (a j - y) (Q *ᵥ y + b)
  let curv (y : Fin n → ℝ) := dotProduct (a j - y) (Q *ᵥ (a j - y))
  have hg_cont : Continuous g :=
    (continuous_const.sub continuous_id).dotProduct
      ((continuous_const.matrix_mulVec continuous_id).add continuous_const)
  have hcurv_cont : Continuous curv :=
    (continuous_const.sub continuous_id).dotProduct
      (continuous_const.matrix_mulVec (continuous_const.sub continuous_id))
  -- Use half the negative limiting derivative as a positive descent margin.
  change g xBar < 0 at hneg
  let ε : ℝ := -(g xBar) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hg_lt : g xBar < -ε := by dsimp [ε]; linarith
  have hg_eventually : ∀ᶠ m in atTop, g (x (ψ m)) < -ε :=
    ((hg_cont.tendsto xBar).comp hlim).eventually (Iio_mem_nhds hg_lt)
  have hcurv_nonneg : 0 ≤ curv xBar :=
    Q.2.posSemidef.dotProduct_mulVec_nonneg (a j - xBar)
  let C : ℝ := curv xBar + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hcurv_lt : curv xBar < C := by dsimp [C]; linarith
  have hcurv_eventually : ∀ᶠ m in atTop, curv (x (ψ m)) < C :=
    ((hcurv_cont.tendsto xBar).comp hlim).eventually (Iio_mem_nhds hcurv_lt)
  let c : ℝ := ε ^ 2 / (2 * C)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hdrop_eventually : ∀ᶠ m in atTop,
      polytope_quadratic_objective Q b (x (ψ m + 1)) ≤
        polytope_quadratic_objective Q b (x (ψ m)) - c := by
    filter_upwards [hg_eventually, hcurv_eventually] with m hm_g hm_curv
    have hd_ne : a j - x (ψ m) ≠ 0 := by
      intro hd
      simpa [hd] using hdescent m
    have hcurv_pos : 0 < curv (x (ψ m)) := Q.2.dotProduct_mulVec_pos hd_ne
    have hnum_lower : ε ≤ -g (x (ψ m)) := by linarith
    have hnum_sq : ε ^ 2 ≤ (-g (x (ψ m))) ^ 2 := by nlinarith
    have hdrop_lower : c ≤ (1 / 2 : ℝ) * curv (x (ψ m)) *
        (-g (x (ψ m)) / curv (x (ψ m))) ^ 2 := by
      have hrewrite :
          (1 / 2 : ℝ) * curv (x (ψ m)) * (-g (x (ψ m)) / curv (x (ψ m))) ^ 2 =
            (-g (x (ψ m))) ^ 2 / (2 * curv (x (ψ m))) := by
        field_simp [hcurv_pos.ne']
      rw [hrewrite]
      dsimp [c]
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * C)
        (by positivity : 0 < 2 * curv (x (ψ m)))).2
      exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hm_curv.le (by positivity : (0 : ℝ) ≤ 2))
          (sq_nonneg ε)).trans
        (mul_le_mul_of_nonneg_right hnum_sq (by positivity : (0 : ℝ) ≤ 2 * C))
    have hstep_eq := hstep m
    change polytope_quadratic_objective Q b (x (ψ m + 1)) =
      polytope_quadratic_objective Q b (x (ψ m)) - (1 / 2 : ℝ) * curv (x (ψ m)) *
        (-g (x (ψ m)) / curv (x (ψ m))) ^ 2 at hstep_eq
    rw [hstep_eq]
    exact sub_le_sub_left hdrop_lower _
  rcases eventually_atTop.mp hdrop_eventually with ⟨N, hN⟩
  exact ⟨c, hc_pos, N, hN⟩

/-- For an antitone, lower-bounded sequence of quadratic objective values satisfying the exact
step law toward `a j` on a strictly increasing subsequence, the directional derivative
toward `a j` at the subsequential limit is nonnegative. -/
theorem derivative_nonneg_of_bddBelow
    {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → Fin n → ℝ}
    {x : ℕ → Fin n → ℝ} {xBar : Fin n → ℝ} {ψ : ℕ → ℕ} {j : Fin l}
    (hmono : StrictMono ψ)
    (hlim : Tendsto (fun m ↦ x (ψ m)) atTop (nhds xBar))
    (hdescent : ∀ m, dotProduct (a j - x (ψ m)) (Q *ᵥ x (ψ m) + b) < 0)
    (hstep : ∀ m,
      let d := a j - x (ψ m)
      let κ := dotProduct d (Q *ᵥ d)
      polytope_quadratic_objective Q b (x (ψ m + 1)) =
        polytope_quadratic_objective Q b (x (ψ m)) -
          (1 / 2 : ℝ) * κ * (-dotProduct d (Q *ᵥ x (ψ m) + b) / κ) ^ 2)
    (hantitone : Antitone (fun k ↦ polytope_quadratic_objective Q b (x k)))
    (hbounded : BddBelow (Set.range fun k ↦ polytope_quadratic_objective Q b (x k))) :
    0 ≤ dotProduct (a j - xBar) (Q *ᵥ xBar + b) := by
  by_contra hneg
  obtain ⟨c, hc_pos, N, hdrop⟩ :=
    exists_uniform_drop_of_neg_derivative hlim hdescent hstep (lt_of_not_ge hneg)
  let f (k : ℕ) := polytope_quadratic_objective Q b (x k)
  have hiter (m : ℕ) : f (ψ (N + m)) ≤ f (ψ N) - (m : ℝ) * c := by
    induction m with
    | zero => simp
    | succ m hm =>
        have hdrop_m : f (ψ (N + m) + 1) ≤ f (ψ (N + m)) - c :=
          hdrop (N + m) (Nat.le_add_right N m)
        have hψ_step : ψ (N + m) + 1 ≤ ψ (N + m + 1) :=
          Nat.succ_le_of_lt (hmono (Nat.lt_succ_self (N + m)))
        -- Antitonicity propagates each fixed drop to the next sampled index.
        have hnext : f (ψ (N + m + 1)) ≤ f (ψ N) - (m : ℝ) * c - c :=
          (hantitone hψ_step).trans (hdrop_m.trans (sub_le_sub_right hm c))
        rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
        exact hnext
  obtain ⟨L, hL⟩ := hbounded
  obtain ⟨m, hm⟩ := exists_nat_gt ((f (ψ N) - L) / c)
  have hlower : L ≤ f (ψ (N + m)) := hL (Set.mem_range_self (ψ (N + m)))
  have hupper : f (ψ N) - (m : ℝ) * c < L := by
    have := (div_lt_iff₀ hc_pos).mp hm
    linarith
  exact (not_lt_of_ge hlower) ((hiter m).trans_lt hupper)

/-- A cluster point of feasible iterates with antitone, lower-bounded quadratic objective
values lies in the hull and admits a minimizing vertex with nonnegative directional derivative
if each step chooses a minimizing vertex with negative derivative and satisfies the exact
quadratic objective step law. -/
theorem exists_stationary_vertex_of_mapClusterPt
    {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → Fin n → ℝ}
    {x : ℕ → polytope_quadratic_feasible_set a} {i : ℕ → Fin l} {xBar : Fin n → ℝ}
    (hxBar : MapClusterPt xBar atTop (fun k ↦ (x k : Fin n → ℝ)))
    (hmin : ∀ k, i k ∈ unconstrained_problem_solutions
      (fun q ↦ dotProduct (a q) (Q *ᵥ (x k : Fin n → ℝ) + b)))
    (hdescent : ∀ k, dotProduct (a (i k) - (x k : Fin n → ℝ)) (Q *ᵥ (x k : Fin n → ℝ) + b) < 0)
    (hstep : ∀ k,
      let d := a (i k) - (x k : Fin n → ℝ)
      let κ := dotProduct d (Q *ᵥ d)
      polytope_quadratic_objective Q b (x (k + 1)) =
        polytope_quadratic_objective Q b (x k) -
          (1 / 2 : ℝ) * κ * (-dotProduct d (Q *ᵥ (x k : Fin n → ℝ) + b) / κ) ^ 2)
    (hantitone : Antitone (fun k ↦ polytope_quadratic_objective Q b (x k)))
    (hbounded : BddBelow (Set.range fun k ↦ polytope_quadratic_objective Q b (x k))) :
    xBar ∈ convexHull ℝ (Set.range a) ∧
      ∃ j, j ∈ unconstrained_problem_solutions (fun q ↦ dotProduct (a q) (Q *ᵥ xBar + b)) ∧
        0 ≤ dotProduct (a j - xBar) (Q *ᵥ xBar + b) := by
  obtain ⟨ψ, j, hψmono, hψlim, hconst⟩ := hxBar.exists_const_subseq i
  refine ⟨clusterPoint_mem_feasibleSet hxBar, j, ?_, ?_⟩
  · exact mem_vertexArgmin_of_tendsto hψlim (fun m ↦ hconst m ▸ hmin (ψ m))
  · refine derivative_nonneg_of_bddBelow hψmono hψlim ?_ ?_ hantitone hbounded
    · intro m
      simpa only [hconst m] using hdescent (ψ m)
    · intro m
      simpa only [hconst m] using hstep (ψ m)

section

variable {Q : positiveDefiniteMatrices n} {b : Fin n → ℝ} {a : Fin l → Fin n → ℝ}
variable {x : ℕ → polytope_quadratic_feasible_set a}
variable {v0 : standardSimplex ℝ (Fin l)} {xStar : Fin n → ℝ}

/-- A boundary optimizer differs from every vertex when the initial feasible iterate
has strictly lower objective value than every vertex. -/
theorem vertex_ne_boundaryOptimizer
    (hboundary :
      IsBoundaryNonExtremeOptimalSolution
        (polytope_quadratic_problem Q b a)
        (convexHull ℝ (Set.range a)) xStar)
    (hinit :
      IsStrictVertexSublevelInitialPoint
        (polytope_quadratic_objective Q b) a (x 0 : Fin n → ℝ) v0)
    (j : Fin l) :
    a j ≠ xStar := by
  intro hj
  have hxStar_data :
      xStar ∈ (convexHull ℝ (Set.range a)) ∧
        IsMinOn (polytope_quadratic_problem Q b a) (convexHull ℝ (Set.range a)) xStar := by
    simpa using hboundary.mem_constrained_problem_solutions
  have hxStar_le_x0 :
      polytope_quadratic_objective Q b xStar ≤
        polytope_quadratic_objective Q b (x 0 : Fin n → ℝ) := by
    -- Compare the optimal boundary point with the initial feasible iterate.
    have hle := hxStar_data.2 (x 0).property
    change polytope_quadratic_problem Q b a xStar ≤
      polytope_quadratic_problem Q b a (x 0 : Fin n → ℝ) at hle
    rw [polytope_quadratic_problem_of_mem Q b a hxStar_data.1,
      polytope_quadratic_problem_of_mem Q b a (x 0).property] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hx0_lt_xStar :
      polytope_quadratic_objective Q b (x 0 : Fin n → ℝ) < polytope_quadratic_objective Q b xStar := by
    -- The strict-vertex-sublevel hypothesis transfers to `xStar` through the assumed equality.
    simpa [hj] using hinit.objective_lt_vertex j
  exact (not_lt_of_ge hxStar_le_x0) hx0_lt_xStar

/-- If the initial feasible iterate has strictly lower objective value than every vertex,
all distances from the boundary optimizer to the finite vertex family have a common positive
lower bound. -/
theorem exists_pos_vertex_dist_lowerBound
    (hboundary :
      IsBoundaryNonExtremeOptimalSolution
        (polytope_quadratic_problem Q b a)
        (convexHull ℝ (Set.range a)) xStar)
    (hinit :
      IsStrictVertexSublevelInitialPoint
        (polytope_quadratic_objective Q b) a (x 0 : Fin n → ℝ) v0) :
    ∃ ε > 0, ∀ j : Fin l, ε ≤ ‖a j - xStar‖ := by
  classical
  by_cases hvertices : (Finset.univ : Finset (Fin l)).Nonempty
  · let ε : ℝ := Finset.univ.inf' hvertices (fun j : Fin l ↦ ‖a j - xStar‖)
    have hε_pos : 0 < ε := by
      -- Every individual vertex distance is positive, so their finite minimum is positive.
      refine (Finset.lt_inf'_iff hvertices).2 ?_
      intro j _
      exact norm_pos_iff.mpr
        (sub_ne_zero.mpr (vertex_ne_boundaryOptimizer (x := x) hboundary hinit j))
    refine ⟨ε, hε_pos, ?_⟩
    intro j
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro j
    exact (hvertices ⟨j, Finset.mem_univ j⟩).elim

end

/-- If the iterates converge to `z` and the selected targets stay uniformly separated from `z`,
then the positive-definite quadratic forms of the nonzero target-minus-iterate differences
have a common positive lower bound at every iteration. -/
theorem exists_pos_directional_curvature_lowerBound_of_tendsto
    (Q : positiveDefiniteMatrices n) {x y : ℕ → Fin n → ℝ} {z : Fin n → ℝ}
    (hx : Tendsto x atTop (nhds z))
    (hsep : ∃ ε > 0, ∀ k : ℕ, ε ≤ ‖y k - z‖)
    (hne : ∀ k : ℕ, y k - x k ≠ 0) :
    ∃ β > 0, ∀ k : ℕ, β ≤ dotProduct (y k - x k) (Q *ᵥ (y k - x k)) := by
  obtain ⟨γ, hγ_pos, hγ_bound⟩ := Matrix.exists_pos_quadraticForm_lowerBound (Q := Q)
  obtain ⟨ε, hε_pos, hε_le⟩ := hsep
  have hdist_tendsto : Tendsto (fun k ↦ ‖x k - z‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hx
  have htail : ∀ᶠ k : ℕ in atTop, ‖x k - z‖ < ε / 2 := by
    -- Convergence to `z` makes the entire tail stay within the `ε / 2` ball.
    have hε_half_pos : 0 < ε / 2 := by positivity
    exact hdist_tendsto.eventually (Iio_mem_nhds hε_half_pos)
  rcases Filter.eventually_atTop.mp htail with ⟨N, hN⟩
  let η : ℝ :=
    min (ε / 2) (Finset.inf' (Finset.range (N + 1)) (by simp) fun k ↦ ‖y k - x k‖)
  have hη_pos : 0 < η := by
    -- Combine the positive tail separation with the finitely many initial positive norms.
    refine lt_min (by positivity) ?_
    exact (Finset.lt_inf'_iff (by simp)).2 fun k _ ↦ norm_pos_iff.mpr (hne k)
  refine ⟨γ * η ^ (2 : ℕ), by positivity, ?_⟩
  intro k
  have hη_le_norm : η ≤ ‖y k - x k‖ := by
    by_cases hk : k ≤ N
    · exact le_trans (min_le_right _ _) (Finset.inf'_le _ (by simpa using hk))
    · have htailk : ‖x k - z‖ < ε / 2 := hN k (Nat.le_of_not_ge hk)
      have htriangle : ‖y k - z‖ ≤ ‖y k - x k‖ + ‖x k - z‖ := by
        simpa only [dist_eq_norm] using dist_triangle (y k) (x k) z
      have htailnorm : ε / 2 ≤ ‖y k - x k‖ := by
        linarith [hε_le k, htriangle]
      exact le_trans (min_le_left _ _) htailnorm
  have hη_sq : η ^ (2 : ℕ) ≤ ‖y k - x k‖ ^ (2 : ℕ) := by
    nlinarith [hη_le_norm, norm_nonneg (y k - x k)]
  exact (mul_le_mul_of_nonneg_left hη_sq hγ_pos.le).trans (hγ_bound (y k - x k))

end PolytopeQuadratic

end
