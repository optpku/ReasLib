module

public import ReasLib.Analysis.Optimization.DualSuperlevelSet
public import FirstOrderMethodsOptimization_Beck_2017.Chap08.DualConstraintVector

open scoped BigOperators

universe u

/- Theorem 8.42 (dual_objective_superlevel_set): the dual-objective superlevel set
`S_μ = {λ ∈ ℝ₊^m : q(λ) ≥ μ}` for the primal set `X`, objective `f`, and constraints `g`. -/
#check (_root_.dual_objective_superlevel_set :
    ∀ {E : Type u} {m : ℕ},
      Set E → (E → ℝ) → (Fin m → E → ℝ) → ℝ → Set (EuclideanSpace ℝ (Fin m)))

/- Theorem 8.42 (mem_dual_objective_superlevel_set): membership means coordinatewise
nonnegativity together with the dual-objective lower bound `μ ≤ q(λ)`. The source constraint
vector has coordinates `g i x`. -/
#check (_root_.mem_dual_objective_superlevel_set :
    ∀ {E : Type u} {m : ℕ} {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ}
      {μ : ℝ} {lam : EuclideanSpace ℝ (Fin m)},
      lam ∈ dual_objective_superlevel_set X f g μ ↔
        (∀ i : Fin m, 0 ≤ lam i) ∧
          (μ : EReal) ≤ lagrangian_dual_objective X f (dual_constraint_vector g) lam)

/- Theorem 8.42 (strict_feasibility_margin): the strict-feasibility slack `min_i {-g_i(x)}` of
the coordinatewise constraint family `g` at `x`. -/
#check (_root_.strict_feasibility_margin : ∀ {E : Type u} {m : ℕ} [NeZero m],
    (Fin m → E → ℝ) → E → ℝ)

/- Theorem 8.42 (strict_feasibility_margin_def): the slack equals the finite minimum of the slack
set. -/
#check (_root_.strict_feasibility_margin_def :
    ∀ {E : Type u} {m : ℕ} [NeZero m] (g : Fin m → E → ℝ) (x : E),
      strict_feasibility_margin g x =
        ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
          (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x))

/- Theorem 8.42 (strict_feasibility_margin_pos): a strictly feasible point has positive slack. -/
#check (_root_.strict_feasibility_margin_pos :
    ∀ {E : Type u} {m : ℕ} [NeZero m] {g : Fin m → E → ℝ} {x : E},
      (∀ i : Fin m, g i x < 0) → 0 < strict_feasibility_margin g x)

/- Theorem 8.42 (strict_feasibility_margin_le_neg_constraint): the slack is bounded above by
every individual slack. -/
#check (_root_.strict_feasibility_margin_le_neg_constraint :
    ∀ {E : Type u} {m : ℕ} [NeZero m] {g : Fin m → E → ℝ} {x : E} (i : Fin m),
      strict_feasibility_margin g x ≤ -g i x)

/- Theorem 8.42 (sum_le_div_strict_feasibility_margin_of_mem_dual_objective_superlevel_set):
at a strictly feasible point, first bound the coordinate sum of a superlevel multiplier by the
objective gap divided by the minimum slack. -/
#check (_root_.sum_le_div_strict_feasibility_margin :
    ∀ {E : Type u} {m : ℕ} [NeZero m]
      {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ}
      {xBar : E} {lam : EuclideanSpace ℝ (Fin m)},
      xBar ∈ X → (∀ i : Fin m, g i xBar < 0) →
      lam ∈ dual_objective_superlevel_set X f g μ →
      (∑ i, lam i) ≤ (f xBar - μ) / strict_feasibility_margin g xBar)

/- Theorem 8.42 (norm_le_sum_coords_of_nonneg): on the nonnegative orthant the Euclidean norm
is bounded by the coordinate sum, including in dimension zero. -/
#check (_root_.norm_le_sum_coords_of_nonneg :
    ∀ {m : ℕ} {lam : EuclideanSpace ℝ (Fin m)},
      (∀ i : Fin m, 0 ≤ lam i) → ‖lam‖ ≤ ∑ i, lam i)

/- Theorem 8.42: if `xBar ∈ X` is strictly feasible, as supplied by Assumption 8.41(E), every
multiplier in the dual-objective superlevel set satisfies the Euclidean-norm bound. Bound the
dual objective by the Lagrangian value at `xBar`, compare each slack with its positive minimum,
and then use the coordinate-sum norm bound. This is the original
`norm_le_div_strict_feasibility_margin_of_mem_dual_objective_superlevel_set` statement. -/
#check (_root_.norm_le_div_strict_feasibility_margin :
    ∀ {E : Type u} {m : ℕ} [NeZero m]
      (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) (xBar : E)
      (lam : EuclideanSpace ℝ (Fin m)),
      xBar ∈ X → (∀ i : Fin m, g i xBar < 0) →
      lam ∈ dual_objective_superlevel_set X f g μ →
      ‖lam‖ ≤ (f xBar - μ) / strict_feasibility_margin g xBar)
