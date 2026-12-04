module

public import Mathlib.Analysis.Convex.Extrema
public import ReasLib.Analysis.Convex.Quasiconvex

public section

/-- A feasible local minimizer of a strictly convex real-valued function on a subset of a
topological real module has strictly smaller value than every other feasible point. -/
theorem StrictConvexOn.lt_of_isLocalMinOn
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {S : Set E} {f : E → ℝ} {xStar x : E}
    (hxStar : xStar ∈ S) (hf : StrictConvexOn ℝ S f) (hmin : IsLocalMinOn f S xStar)
    (hx : x ∈ S) (hxx : x ≠ xStar) :
    f xStar < f x := by
  have hminStar : IsMinOn f S xStar :=
    IsMinOn.of_isLocalMinOn_of_convexOn hxStar hmin hf.convexOn
  by_contra hlt
  have hle : f x ≤ f xStar := le_of_not_gt hlt
  have hminX : IsMinOn f S x := fun y hy ↦ le_trans hle (hminStar hy)
  exact hxx (hf.eq_of_isMinOn hminStar hminX hxStar hx).symm

/-- The set of feasible global minimizers of a convex function into an ordered module is convex. -/
theorem ConvexOn.convex_constrained_problem_solutions
    {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 E] [Module 𝕜 β] [PosSMulMono 𝕜 β]
    {s : Set E} {f : E → β} (hf : ConvexOn 𝕜 s f) :
    Convex 𝕜 (constrained_problem_solutions f s) :=
  hf.quasiconvexOn.convex_constrained_problem_solutions

/-- If a strictly convex objective attains its minimum on its domain, it has a unique
feasible minimizer. -/
theorem StrictConvexOn.existsUnique_mem_solutions
    {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module 𝕜 β] [PosSMulMono 𝕜 β]
    {s : Set E} {f : E → β} (hf : StrictConvexOn 𝕜 s f)
    (h : (constrained_problem_solutions f s).Nonempty) :
    ∃! x, x ∈ constrained_problem_solutions f s := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  exact hf.eq_of_isMinOn hy.2 hx.2 hy.1 hx.1
