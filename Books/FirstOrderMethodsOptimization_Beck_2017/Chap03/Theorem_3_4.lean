import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import ReasLib.Analysis.Convex.Subdifferential.Existence

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check (_root_.subdifferentialAt : (E → ℝ) → E → Set (StrongDual ℝ E))

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 3.4. Every real-valued convex function on a finite-dimensional real normed space
has a continuous-dual subgradient at every point. -/
#check (_root_.subdifferentialAt_nonempty_of_convexOn :
  ∀ {f : E → ℝ}, ConvexOn ℝ Set.univ f → ∀ x : E,
    (_root_.subdifferentialAt f x).Nonempty)

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.innerProductSubdifferentialAt : (E → ℝ) → E → Set E)

#check (_root_.mem_innerProductSubdifferentialAt_iff :
  ∀ {f : E → ℝ} {x z : E},
    z ∈ _root_.innerProductSubdifferentialAt f x ↔
      InnerProductSpace.toDualMap ℝ E z ∈ _root_.subdifferentialAt f x)

end
