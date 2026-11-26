module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Topology.Instances.EReal.Function

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A constrained convex Lipschitz minimization problem has a nonempty closed convex
feasible set and a globally convex real-valued objective with the specified Lipschitz bound. -/
class IsConvexLipschitzConstrainedMinimizationProblem
    (h : E → ℝ) (C : Set E) (ℓh : NNReal) : Prop where
  constraint_nonempty : C.Nonempty
  constraint_closed : IsClosed C
  constraint_convex : Convex ℝ C
  objective_convex : ConvexOn ℝ Set.univ h
  objective_lipschitz : LipschitzWith ℓh h

/-- Nonemptiness, closedness and convexity of the feasible set, together with global
convexity and the specified Lipschitz bound for the objective, form a constrained convex
Lipschitz minimization problem. -/
instance IsConvexLipschitzConstrainedMinimizationProblem.of_facts
    (h : E → ℝ) (C : Set E) (ℓh : NNReal)
    [facts : Fact (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧
      ConvexOn ℝ Set.univ h ∧ LipschitzWith ℓh h)] :
    IsConvexLipschitzConstrainedMinimizationProblem h C ℓh where
  constraint_nonempty := facts.out.1
  constraint_closed := facts.out.2.1
  constraint_convex := facts.out.2.2.1
  objective_convex := facts.out.2.2.2.1
  objective_lipschitz := facts.out.2.2.2.2

/-- A constrained convex Lipschitz minimization problem canonically makes the real-valued
objective proper after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_proper
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    IsProperExtendedRealFunction h.toEReal :=
  Function.toEReal_isProper h

/-- A constrained convex Lipschitz minimization problem makes the real-valued objective
lower semicontinuous after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_lowerSemicontinuous
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    LowerSemicontinuous h.toEReal :=
  Function.toEReal_lowerSemicontinuous_of_lipschitz hproblem.objective_lipschitz

/-- A constrained convex Lipschitz minimization problem makes the real-valued objective convex
after coercion to `EReal`. -/
theorem IsConvexLipschitzConstrainedMinimizationProblem.objective_toEReal_convex
    {h : E → ℝ} {C : Set E} {ℓh : NNReal}
    (hproblem : IsConvexLipschitzConstrainedMinimizationProblem h C ℓh) :
    is_convex_function h.toEReal :=
  Function.toEReal_isConvexFunction hproblem.objective_convex

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A proper, lower-semicontinuous convex extended-real objective on a real inner-product
space, with a nonempty closed convex feasible set contained in the interior of its effective
domain, a specified nonempty set of feasible minimizers, and a real optimal value equal to the
greatest lower bound of the feasible objective values. -/
class IsConstrainedConvexProblem
    (f : E → EReal) (C XStar : Set E) (fOpt : ℝ) : Prop
    extends IsProperExtendedRealFunction f where
  closed : LowerSemicontinuous f
  convex : is_convex_function f
  feasible_nonempty : C.Nonempty
  feasible_closed : IsClosed C
  feasible_convex : Convex ℝ C
  feasible_subset_interior_effective_domain : C ⊆ interior (effective_domain f)
  optimal_set_eq : XStar = constrained_problem_solutions f C
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB : IsGLB (f '' C) (fOpt : EReal)

/-- A constrained convex problem packages both existence of minimizers and the
greatest-lower-bound characterization of the optimal value. -/
instance instFactConstrainedConvexOptimalSetNonemptyAndOptimalValueIsGLB
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    [h : IsConstrainedConvexProblem f C XStar fOpt] :
    Fact (XStar.Nonempty ∧ IsGLB (f '' C) (fOpt : EReal)) where
  out := ⟨h.optimal_set_nonempty, h.optimal_value_isGLB⟩


namespace IsConstrainedConvexProblem

/-- For a constrained convex problem on a finite-dimensional real inner-product space,
the real part of the objective is continuous at every interior point of its effective domain. -/
theorem continuousAt_toReal
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E}
    (hy : y ∈ interior (effective_domain f)) :
    ContinuousAt (fun z : E ↦ (f z).toReal) y := by
  have hconv :
      ConvexOn ℝ (effective_domain f) (fun z : E ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function h_problem.convex
      (fun z hz ↦ h_problem.ne_bot z)
  have hcontOn :
      ContinuousOn (fun z : E ↦ (f z).toReal) (interior (effective_domain f)) :=
    hconv.continuousOn_interior
  -- The interior of a convex domain is open, so continuity within the interior is ordinary
  -- continuity at the chosen point.
  exact (hcontOn y hy).continuousAt (isOpen_interior.mem_nhds hy)

/-- A feasible point of a constrained convex problem whose real objective value equals the
recorded optimum `fOpt` belongs to the specified optimal set `XStar`. -/
theorem mem_optimal_of_toReal_eq
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E}
    (hyC : y ∈ C) (hyOpt : (f y).toReal = fOpt) :
    y ∈ XStar := by
  have hyDom : y ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hyC)
  have hyTop : f y ≠ ⊤ := ne_of_lt hyDom
  have hyBot : f y ≠ ⊥ := h_problem.ne_bot y
  have hyEq : f y = (fOpt : EReal) := by
    calc
      f y = (((f y).toReal : ℝ) : EReal) := by
        symm
        exact EReal.coe_toReal hyTop hyBot
      _ = (fOpt : EReal) := by
        simp [hyOpt]
  rw [h_problem.optimal_set_eq, mem_constrained_problem_solutions_iff_mem_and_forall_le]
  refine ⟨hyC, ?_⟩
  intro z hzC
  have hzImage : f z ∈ f '' C := ⟨z, hzC, rfl⟩
  have hglb : (fOpt : EReal) ≤ f z := h_problem.optimal_value_isGLB.left hzImage
  simpa [hyEq] using hglb

/-- At every feasible point of a constrained convex problem, the real objective value
is at least the optimal value. -/
theorem objective_gap_nonneg
    {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt) {y : E} (hy : y ∈ C) :
    0 ≤ (f y).toReal - fOpt := by
  have hyImage : f y ∈ f '' C := by
    exact ⟨y, hy, rfl⟩
  have hlower : (fOpt : EReal) ≤ f y :=
    h_problem.optimal_value_isGLB.1 hyImage
  have hyDom : y ∈ effective_domain f := by
    -- Feasibility puts `y` inside the finite-valued domain of the objective.
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hy)
  have hyTop : f y ≠ ⊤ := ne_of_lt hyDom
  have hyBot : f y ≠ ⊥ := h_problem.ne_bot y
  have hvalue_eq :
      (((f y).toReal : ℝ) : EReal) = f y := by
    -- Feasible objective values are finite, so coercing back from `toReal` recovers them.
    exact EReal.coe_toReal hyTop hyBot
  have hreal : fOpt ≤ (f y).toReal := by
    exact EReal.coe_le_coe_iff.mp (hlower.trans_eq hvalue_eq.symm)
  exact sub_nonneg.mpr hreal

end IsConstrainedConvexProblem

end
