module

public import ReasLib.Optimization.Optimality.ConstraintBoundary

@[expose] public section

universe u

/- The original source definitions and their exact defining equations are retained here for
traceability. Feasible maximizers are now represented by `constrained_problem_solutions` with
the order-dual objective, and the feasible regions by their predicate sets.

The optimal solution set of maximizing `g` over the feasible region `s`.
def optimalSolutionSet (g : E → ℝ) (s : Set E) : Set E :=
  {y | y ∈ s ∧ IsMaxOn g s y}

The feasible region cut out by the single constraint `f1 ≤ 0`.
def oneConstraintFeasibleRegion (f1 : E → ℝ) : Set E :=
  {y | f1 y ≤ 0}

The feasible region cut out by the two constraints `f1 ≤ 0` and `f2 ≤ 0`.
def twoConstraintFeasibleRegion (f1 f2 : E → ℝ) : Set E :=
  {y | f1 y ≤ 0 ∧ f2 y ≤ 0}

The boundary slice of the `f1 ≤ 0` feasible region where `f2 = 0`.
def boundaryConstraintFeasibleRegion (f1 f2 : E → ℝ) : Set E :=
  {y | f1 y ≤ 0 ∧ f2 y = 0}

The alternative that the unique one-constraint maximizer remains the unique
two-constraint maximizer.
def optimalSolutionSetSingletonCase (g f1 f2 : E → ℝ) (yTilde : E) : Prop :=
  f2 yTilde ≤ 0 ∧ optimalSolutionSet g (twoConstraintFeasibleRegion f1 f2) = {yTilde}

The alternative that the two-constraint optimal set is exactly the boundary-constrained
maximizer set.
def optimalSolutionSetBoundaryCase (g f1 f2 : E → ℝ) (yTilde : E) : Prop :=
  0 < f2 yTilde ∧
    optimalSolutionSet g (twoConstraintFeasibleRegion f1 f2) =
      optimalSolutionSet g (boundaryConstraintFeasibleRegion f1 f2)

-/

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {g : E → ℝ} {s : Set E} {y : E}

/- mem_optimalSolutionSet: membership means feasibility together with maximization. -/
#check (mem_constrained_problem_solutions_iff
    (f := fun x => OrderDual.toDual (g x)) (C := s) (x := y) :
  y ∈ constrained_problem_solutions (fun x => OrderDual.toDual (g x)) s ↔
    y ∈ s ∧ IsMaxOn g s y)

end

/- exists_boundary_point_gt_of_mem_twoConstraint_of_f2_lt_zero: strict improvement to the
zero-level slice of the second constraint. -/
#check (ReasLib.Optimization.exists_boundary_point_gt_of_unique_maximizer :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], ∀
    (g f1 f2 : E → ℝ) (hg_concave : ConcaveOn ℝ Set.univ g)
    (hf1_convex : ConvexOn ℝ Set.univ f1) (hf2_convex : ConvexOn ℝ Set.univ f2)
    (yTilde : E)
    (hyTilde :
      constrained_problem_solutions (fun x => OrderDual.toDual (g x)) ({x | f1 x ≤ 0}) = {yTilde})
    {y : E} (hy : y ∈ {x | f1 x ≤ 0 ∧ f2 x ≤ 0})
    (hy_f2_lt : f2 y < 0) (hyTilde_f2_pos : 0 < f2 yTilde),
    ∃ z, z ∈ {x | f1 x ≤ 0 ∧ f2 x = 0} ∧ g y < g z)

/- Lemma 8.4: the original theorem
`optimalSolutionSet_xor_singleton_or_boundary_of_unique_one_constraint_solution`, currently
named `optimalSolutionSet_xor_singleton_or_boundary`, states the exclusive alternatives for
maximizers after imposing a second convex inequality constraint. -/
#check (ReasLib.Optimization.optimalSolutionSet_xor_singleton_or_boundary :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], ∀
    (g f1 f2 : E → ℝ) (hg_concave : ConcaveOn ℝ Set.univ g)
    (hf1_convex : ConvexOn ℝ Set.univ f1) (hf2_convex : ConvexOn ℝ Set.univ f2)
    (yTilde : E)
    (hyTilde :
      constrained_problem_solutions (fun x => OrderDual.toDual (g x)) ({x | f1 x ≤ 0}) = {yTilde}),
    Xor'
      (f2 yTilde ≤ 0 ∧ constrained_problem_solutions (fun x => OrderDual.toDual (g x)) ({x | f1 x ≤ 0 ∧ f2 x ≤ 0}) = {yTilde})
      (0 < f2 yTilde ∧
      constrained_problem_solutions (fun x => OrderDual.toDual (g x)) ({x | f1 x ≤ 0 ∧ f2 x ≤ 0}) =
        constrained_problem_solutions (fun x => OrderDual.toDual (g x)) ({x | f1 x ≤ 0 ∧ f2 x = 0})))
