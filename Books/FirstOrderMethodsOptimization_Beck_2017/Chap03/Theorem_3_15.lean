import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Analysis.Convex.Subdifferential.Basic
import ReasLib.Analysis.Convex.FiniteDomain
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.Sublinear
import ReasLib.Analysis.Convex.SubdifferentialSum
import ReasLib.Analysis.Convex.Subdifferential.Sum

open Filter
open scoped Pointwise Topology

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/- Theorem 3.15 (1): unconditional subdifferential inclusion. -/
#check (_root_.sum_subdifferential_subset_subdifferential_add :
    ∀ (f₁ f₂ : E → EReal) (x : E),
    ∂ f₁(x) + ∂ f₂(x) ⊆ ∂ (f₁ + f₂)(x))

/-- Companion to Theorem 3.15 (1): if `f₁` and `f₂` are convex, never attain `⊥`, and `x` lies
in both effective domains, then the pointwise sum of the two subdifferentials at `x` is
contained in the subdifferential of the pointwise sum. -/
theorem sum_subdifferential_subset_subdifferential_add_of_convex_effectiveDomain
    (f₁ f₂ : E → EReal) (x : E)
    (h_ne_bot₁ : ∀ y, f₁ y ≠ ⊥)
    (h_ne_bot₂ : ∀ y, f₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ effective_domain f₁)
    (hx₂ : x ∈ effective_domain f₂) :
    ∂ f₁(x) + ∂ f₂(x) ⊆ ∂ (f₁ + f₂)(x) := by
  let _ := h_ne_bot₁
  let _ := h_ne_bot₂
  let _ := hconvex₁
  let _ := hconvex₂
  let _ := hx₁
  let _ := hx₂
  simpa using sum_subdifferential_subset_subdifferential_add f₁ f₂ x

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Theorem 3.15 (2): interior finite-domain stability. -/
#check (_root_.memInterior_finiteDomain_add_of_memInteriors :
    ∀ {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)),
    x ∈ interior (finite_domain (f₁ + f₂)))

/- Theorem 3.15 (2): directional derivative bound for addition. -/
#check (_root_.directionalDerivativeToReal_add_le_of_memInteriors :
    ∀ {f₁ f₂ : E → EReal} {x d : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)),
    (directional_derivative (f₁ + f₂) x d).toReal ≤
      (directional_derivative f₁ x d).toReal + (directional_derivative f₂ x d).toReal)

/- Theorem 3.15 (2): dominated linear splitting foundation. -/
#check (_root_.exists_linearSplit_le_sublinearSum :
    ∀ {p₁ p₂ : E → ℝ} {g : Module.Dual ℝ E}
    (hp₁_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₁ (a • v) = a * p₁ v)
    (hp₁_add : ∀ u v : E, p₁ (u + v) ≤ p₁ u + p₁ v)
    (hp₂_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₂ (a • v) = a * p₂ v)
    (hp₂_add : ∀ u v : E, p₂ (u + v) ≤ p₂ u + p₂ v)
    (hg : ∀ d : E, g d ≤ p₁ d + p₂ d),
    ∃ g₁ g₂ : Module.Dual ℝ E,
      g = g₁ + g₂ ∧
        (∀ d : E, g₁ d ≤ p₁ d) ∧
        ∀ d : E, g₂ d ≤ p₂ d)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Theorem 3.15 (2): decomposition of subgradients of a sum. -/
#check (_root_.mem_sum_subdifferential_of_mem_subdifferential_add :
    ∀ {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂))
    {g : Module.Dual ℝ E}
    (hg : g ∈ ∂(f₁ + f₂)(x)),
    g ∈ ∂ f₁(x) + ∂ f₂(x))

/- Theorem 3.15 (2): exact subdifferential sum rule. -/
#check (_root_.subdifferential_add_eq_sum_subdifferential_of_mem_interiors :
    ∀ (f₁ f₂ : E → EReal) (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)),
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x))

/-- Companion to Theorem 3.15: if `f₁` and `f₂` are proper convex extended-real-valued functions
and `x`
lies in the interior of the effective domains of `f₁` and `f₂`, then the subdifferential of the
pointwise sum is exactly the pointwise sum of the two subdifferentials. -/
theorem subdifferential_add_eq_sum_subdifferential_of_proper_convex
    (f₁ f₂ : E → EReal) [IsProperExtendedRealFunction f₁] [IsProperExtendedRealFunction f₂] (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (effective_domain f₁))
    (hx₂ : x ∈ interior (effective_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  let h_ne_bot₁ : ∀ y, f₁ y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  let h_ne_bot₂ : ∀ y, f₂ y ≠ ⊥ := IsProperExtendedRealFunction.ne_bot
  simpa [finite_domain_eq_effective_domain h_ne_bot₁,
    finite_domain_eq_effective_domain h_ne_bot₂] using
    subdifferential_add_eq_sum_subdifferential_of_mem_interiors f₁ f₂ x hconvex₁ hconvex₂
      (by
        simpa [finite_domain_eq_effective_domain h_ne_bot₁]
          using hx₁)
      (by
        simpa [finite_domain_eq_effective_domain h_ne_bot₂]
          using hx₂)

end
