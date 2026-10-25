module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
public import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
public import ReasLib.Analysis.Convex.DirectionalDerivative

@[expose] public section

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

alias convexFunctionNeBotOfMemInteriorFiniteDomain := valueNeBotOfMemInteriorFiniteDomain

/- Helper for Lemma 3.2.1: one interior finite-domain point of a convex function rules out the
value `⊥` globally. -/
#check (valueNeBotOfMemInteriorFiniteDomain :
  ∀ (f : E → EReal) (x : E)
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    ∀ y : E, f y ≠ ⊥)

/- Helper for Lemma 3.2.1: a convex function with an interior finite-domain point is proper. -/
#check (properExtendedRealFunctionOfConvexInteriorFiniteDomain :
  ∀ (f : E → EReal) (x : E)
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    IsProperExtendedRealFunction f)

/- Helper for Lemma 3.2.1: points along a short positive ray from `x` stay in the finite domain
of `f`. -/
#check (eventuallyMemFiniteDomainAlong :
  ∀ (f : E → EReal) (x : E)
    (hx : x ∈ interior (finite_domain f)) (d : E),
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain f)

/- Helper for Lemma 3.2.1: once the directional derivative exists with a finite real value, the
finite-valued real quotient has the same right-hand limit. -/
#check (tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt :
  ∀ (f : E → EReal) (x : E)
    (hx : x ∈ interior (finite_domain f)) {d : E} {ℓ : ℝ}
    (h : has_directional_derivative_at f x d (ℓ : EReal)),
    Tendsto (fun α : ℝ ↦ ((f (x + α • d)).toReal - (f x).toReal) / α)
      (𝓝[>] (0 : ℝ)) (𝓝 ℓ))

/- Helper for Lemma 3.2.1: every directional derivative at an interior finite-domain point is a
finite extended real number, so the derivative function is proper. -/
#check (directionalDerivativeIsProperExtendedRealFunction :
  ∀ (f : E → EReal) (x : E)
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    IsProperExtendedRealFunction (directional_derivative f x))

/- Helper for Lemma 3.2.1: the directional derivative satisfies the segment inequality in the
direction variable. -/
#check (directionalDerivativeSegmentIneq :
  ∀ (f : E → EReal) (x : E)
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {d₁ d₂ : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1),
    directional_derivative f x (t • d₁ + (1 - t) • d₂) ≤
      (t : EReal) * directional_derivative f x d₁ + (1 - t : EReal) * directional_derivative f x d₂)

/- Helper for Lemma 3.2.1: nonnegative scalar multiplication transports a finite directional
derivative by the same scalar. -/
#check (hasDirectionalDerivativeAtNonnegSmul :
  ∀ (f : E → EReal) (x : E)
    (hx : x ∈ interior (finite_domain f)) {d : E} {a ℓ : ℝ}
    (ha : 0 ≤ a) (h : has_directional_derivative_at f x d (ℓ : EReal)),
    has_directional_derivative_at f x (a • d) ((a * ℓ : ℝ) : EReal))

/- Lemma 3.2.1 (1): for a convex extended-real-valued function and an interior point of its finite
domain, the directional derivative is a convex extended-real-valued function of the direction. -/
#check (directional_derivative_is_convex_function :
  ∀ (f : E → EReal) (x : E)
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)),
    is_convex_function (directional_derivative f x))

/- Lemma 3.2.1 (2): for a convex extended-real-valued function and an interior point of its finite
domain, the directional derivative is positively homogeneous in the direction variable. -/
#check (directional_derivative_nonneg_smul :
  ∀ (f : E → EReal) (x : E)
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    (a : ℝ) (ha : 0 ≤ a) (d : E),
    directional_derivative f x (a • d) = (a : EReal) * directional_derivative f x d)

end
