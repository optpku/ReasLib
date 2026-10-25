import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import ReasLib.Analysis.Convex.Subdifferential.Basic
import ReasLib.Analysis.Convex.FiniteDomain
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative
import ReasLib.Analysis.Convex.Subdifferential.Sum

open Filter
open scoped BigOperators Pointwise Topology

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type u} [Fintype ι]

/- Helper for Theorem 3.16: the subdifferential of the zero function is the singleton `{0}`. -/
#check (_root_.subdifferential_zero :
    ∀ (x : E),
    ∂ (fun _ : E ↦ (0 : EReal))(x) = ({0} : Set (Module.Dual ℝ E)))

omit [Fintype ι] in
/- Helper for Theorem 3.16: any finite pointwise sum of subdifferentials is contained in the
subdifferential of the corresponding finite pointwise sum of functions. -/
#check (_root_.sum_subdifferential_subset_subdifferential_finset_sumOn :
    ∀ (f : ι → E → EReal) (x : E) (s : Finset ι),
    s.sum (fun i ↦ ∂ (f i)(x)) ⊆ ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x))

/- Weak rule in Theorem 3.16 (1): the owner-level finite-sum subdifferential inclusion. -/
#check (_root_.sum_subdifferential_subset_subdifferential_finset_sum :
    ∀ (f : ι → E → EReal) (x : E),
    (∑ i, ∂ f i(x)) ⊆ ∂ (fun y ↦ ∑ i, f i y)(x))

/-- Companion to Theorem 3.16 (1): if `f₁, …, f_m` are proper convex extended-real-valued
functions and
`x ∈ ⋂ i, effective_domain (f i)`, then the pointwise sum of the subdifferentials at `x` is
contained in the subdifferential of the pointwise sum at `x`. -/
theorem sum_subdifferential_subset_subdifferential_finset_sum_of_proper_convex
    (f : ι → E → EReal) (x : E)
    (hproper : ∀ i, IsProperExtendedRealFunction (f i))
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, effective_domain (f i)) :
    (∑ i, ∂ f i(x)) ⊆ ∂ (fun y ↦ ∑ i, f i y)(x) := by
  -- The owner-level weak rule already contains the full conclusion.
  let _ := hproper
  let _ := hconvex
  let _ := hx
  simpa using sum_subdifferential_subset_subdifferential_finset_sum (f := f) (x := x)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type u} [Fintype ι]

omit [Fintype ι] in
/- Helper for Theorem 3.16: a finite pointwise sum of convex summands remains convex once every
summand is finite on a common interior point. -/
#check (_root_.is_convex_function_finset_sumOn :
    ∀ (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))),
    is_convex_function (fun y ↦ s.sum (fun i ↦ f i y)))

omit [Fintype ι] in
/- Helper for Theorem 3.16: a common interior finite-domain point for the summands remains an
interior finite-domain point for any finite pointwise sum. -/
#check (_root_.memInterior_finiteDomain_finset_sumOn :
    ∀ (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))),
    x ∈ interior (finite_domain (fun y ↦ s.sum (fun i ↦ f i y))))

/- Helper for Theorem 3.16: at an interior finite-domain point of a convex function, every
directional derivative is finite and equals its `toReal` coercion. -/
#check (_root_.directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain :
    ∀ {f : E → EReal} {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal))

/- Helper for Theorem 3.16: the real-valued directional derivative is subadditive in the
direction variable at an interior finite-domain point. -/
#check (_root_.directionalDerivativeToReal_add_le_at_interior_finiteDomain :
    ∀ {f : E → EReal} {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal)

/- Helper for Theorem 3.16: at an interior finite-domain point, the real-valued directional
derivative satisfies the sublinear hypotheses needed for the Hahn-Banach splitting step. -/
#check (_root_.directionalDerivativeToRealSublinear_of_memInterior_finiteDomain :
    ∀ {f : E → EReal} {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal)

/- Helper for Theorem 3.16: a linear functional dominated by the real-valued directional
derivative belongs to the subdifferential at an interior finite-domain point. -/
#check (_root_.dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain :
    ∀ {f : E → EReal} {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal),
    g ∈ ∂ f(x))

/- Helper for Theorem 3.16: every subgradient pairing is bounded above by the directional
derivative at an interior finite-domain point. -/
#check (_root_.subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain :
    ∀ {f : E → EReal} {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)),
    (g d : EReal) ≤ directional_derivative f x d)

/- Helper for Theorem 3.16: any subgradient of a two-block pointwise sum at a common interior
finite-domain point splits into subgradients of the two blocks. -/
#check (_root_.mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior :
    ∀ {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂))
    {g : Module.Dual ℝ E}
    (hg : g ∈ ∂(f₁ + f₂)(x)),
    g ∈ ∂ f₁(x) + ∂ f₂(x))

/- Helper for Theorem 3.16: the exact two-function sum rule holds at a common interior
finite-domain point without adding extra finite-dimensional assumptions. -/
#check (_root_.subdifferential_add_eq_sum_subdifferential_at_commonInterior :
    ∀ (f₁ f₂ : E → EReal) (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)),
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x))

omit [Fintype ι] in
/- Helper for Theorem 3.16: the exact finite-sum rule holds for any finite partial sum once the
summands share a common interior finite-domain point. -/
#check (_root_.subdifferential_finset_sum_eq_sum_subdifferential_sumOn :
    ∀ (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))),
    ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) = s.sum (fun i ↦ ∂ (f i)(x)))

/- Theorem 3.16 (2): at a common interior finite-domain point, the subdifferential of a finite
pointwise sum is exactly the pointwise sum of the individual subdifferentials.
The source spelling
`subdifferential_finset_sum_eq_sum_subdifferential_of_mem_iInter_interior_finiteDomain`
is represented by the canonical theorem checked below. -/
#check (_root_.subdifferential_finset_sum_eq_sum_subdifferential :
    ∀ (f : ι → E → EReal) (x : E)
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, interior (finite_domain (f i))),
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ f i(x))

/-- Companion to Theorem 3.16 (2): if each summand is a proper convex extended-real-valued
function and
`x ∈ ⋂ i, interior (effective_domain (f i))`, then the subdifferential of the finite pointwise sum
is exactly the pointwise sum of the individual subdifferentials. -/
theorem subdifferential_finset_sum_eq_sum_subdifferential_of_mem_iInter_interior
    (f : ι → E → EReal) (x : E)
    (hproper : ∀ i, IsProperExtendedRealFunction (f i))
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, interior (effective_domain (f i))) :
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ f i(x) := by
  have hx_finite : x ∈ ⋂ i, interior (finite_domain (f i)) := by
    rw [Set.mem_iInter]
    intro i
    have hx_i : x ∈ interior (effective_domain (f i)) := (Set.mem_iInter.mp hx) i
    simpa [finite_domain_eq_effective_domain (hproper i).ne_bot] using hx_i
  -- Rewrite the source-facing interior-effective-domain hypotheses back to the owner theorem.
  simpa using
    subdifferential_finset_sum_eq_sum_subdifferential
      (f := f) (x := x) hconvex hx_finite

end
