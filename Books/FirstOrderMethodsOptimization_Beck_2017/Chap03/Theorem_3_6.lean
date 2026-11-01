import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_2
import ReasLib.Analysis.Convex.EffectiveDomainInterior
import ReasLib.Analysis.Convex.Separation
import ReasLib.Analysis.Convex.SubdifferentialExistence
import ReasLib.Analysis.Convex.Subdifferential.Existence

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- Helper for Theorem 3.6: if `f x = ⊥`, then the zero functional is already a subgradient at
`x`. -/
#check (_root_.zero_mem_subdifferential_of_eq_bot :
    ∀ (f : E → EReal) (x : E) (hx : x ∈ effective_domain f) (hfx : f x = ⊥),
    (0 : Module.Dual ℝ E) ∈ ∂ f(x))

/- Helper for Theorem 3.6: translating `effective_domain f` by `-x` along the direction of its
affine span turns the relative-interior hypothesis at `x` into an ordinary interior statement at
`0`. -/
#check (_root_.translatedEffectiveDomainZero_mem_interior :
    ∀ (f : E → EReal) (x : E) (hx : x ∈ intrinsicInterior ℝ (effective_domain f)),
    (0 : (affineSpan ℝ (effective_domain f)).direction) ∈
      interior
        {v : (affineSpan ℝ (effective_domain f)).direction | x + (v : E) ∈ effective_domain f})

/- Helper for Theorem 3.6: once `f x` avoids `⊥` at a relative-interior point of
`effective_domain f`, convexity prevents `f` from taking the value `⊥` anywhere else on the
effective domain. -/
#check (_root_.neBot_on_effectiveDomain_of_neBot_at_relativeInterior :
    ∀ (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) (hfx : f x ≠ ⊥),
    ∀ y ∈ effective_domain f, f y ≠ ⊥)

/- Helper for Theorem 3.6: the graph point `(0, φ 0)` of a convex real-valued function on a
domain containing `0` admits a supporting functional on its epigraph. -/
#check (_root_.supportAtGraphPoint_of_convexEpigraph :
    ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {domP : Set P} {φ : P → ℝ} (hφ : ConvexOn ℝ domP φ) (hzero_dom : (0 : P) ∈ domP),
    ∃ L : StrongDual ℝ (P × ℝ), L ≠ 0 ∧
      ∀ p : P × ℝ, p.1 ∈ domP → φ p.1 ≤ p.2 → L p ≤ L (0, φ 0))

/- Helper for Theorem 3.6: any supporting functional at the graph point of a convex epigraph has
strictly negative vertical coefficient once the domain has interior at `0`. -/
#check (_root_.verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph :
    ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {domP : Set P} {φ : P → ℝ} {L : StrongDual ℝ (P × ℝ)}
    (hzero_int : (0 : P) ∈ interior domP) (hLne : L ≠ 0)
    (hLsup : ∀ p : P × ℝ, p.1 ∈ domP → φ p.1 ≤ p.2 → L p ≤ L (0, φ 0)),
    L (0, (1 : ℝ)) < 0)

/- Theorem 3.6: if `f` is convex and `x` lies in the relative interior of `dom(f)`, then the
subdifferential `∂ f(x)` is nonempty. -/
#check (_root_.subdifferential_nonempty_at_relativeInterior_point :
    ∀ (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)),
    (∂ f(x)).Nonempty)

/- Bridge companion: a relative-interior point of `dom(f)` belongs to `dom(∂ f)`. -/
#check (_root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain :
    ∀ (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)),
    x ∈ subdifferential_domain f)

end
