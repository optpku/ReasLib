import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_12
import ReasLib.Analysis.Convex.NormalCone

universe u

open scoped Pointwise

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Definition 3.3: the normal cone consists of algebraic linear functionals nonpositive on
every feasible displacement, and is empty outside the set. -/
#check (normal_cone : Set E → E → Set (Module.Dual ℝ E))

#check (normal_cone_eq_polar_cone_of_mem :
  ∀ (S : Set E) {x : E}, x ∈ S →
    normal_cone S x = polar_cone (S -ᵥ ({x} : Set E)))

#check (mem_normal_cone :
  ∀ (S : Set E) {x : E}, x ∈ S → ∀ y : Module.Dual ℝ E,
    y ∈ normal_cone S x ↔ ∀ z ∈ S, y (z - x) ≤ 0)

#check (normal_cone_eq_empty_of_not_mem :
  ∀ (S : Set E) {x : E}, x ∉ S → normal_cone S x = ∅)

end
