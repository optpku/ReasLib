module

public import ReasLib.Analysis.Calculus.Gradient
public import ReasLib.Analysis.Calculus.FDerivWithin
public import ReasLib.Analysis.Calculus.Curve

@[expose] public section

section Chap06
section Section04

/-- Helper for Proposition 6.10: packages the pointwise differentiability and
gradient product identity at a fixed point. -/
private lemma helperForProposition_6_10_gradientProduct_pointwiseRule
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      DifferentiableAt ℝ (fun y => f y * g y) x ∧
        gradient (fun y => f y * g y) x =
          g x • gradient f x + f x • gradient g x := by
  intro hf hg
  refine ⟨hf.mul hg, ?_⟩
  exact
    gradient_mul hf hg

/-- Helper for Proposition 6.10: global differentiability of the product and
the gradient product rule at every point. -/
private lemma helperForProposition_6_10_gradientProduct_globalRule
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} :
    (Differentiable ℝ f ∧ Differentiable ℝ g) →
      Differentiable ℝ (fun y => f y * g y) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          gradient (fun z => f z * g z) y =
            g y • gradient f y + f y • gradient g y := by
  intro hDiff
  rcases hDiff with ⟨hf, hg⟩
  refine ⟨hf.mul hg, ?_⟩
  intro y
  exact
    gradient_mul (hf y) (hg y)

/-- Proposition 6.10 (Product rule for gradients): if `f, g : ℝⁿ → ℝ` are
differentiable at `x`, then `fg` is differentiable at `x` and
`∇(fg)(x) = g(x) • ∇f(x) + f(x) • ∇g(x)`. If `f` and `g` are differentiable on
all of `ℝⁿ`, then `fg` is differentiable on `ℝⁿ` and this identity holds for every
point. -/
theorem gradient_product_rule
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    :
    (∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
        DifferentiableAt ℝ (fun y => f y * g y) x ∧
          gradient (fun y => f y * g y) x =
            g x • gradient f x + f x • gradient g x) ∧
    ((Differentiable ℝ f ∧ Differentiable ℝ g) →
      Differentiable ℝ (fun y => f y * g y) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          gradient (fun z => f z * g z) y =
            g y • gradient f y + f y • gradient g y) := by
  constructor
  · intro x hf hg
    exact
      helperForProposition_6_10_gradientProduct_pointwiseRule
        (f := f) (g := g) (x := x) hf hg
  · intro hDiff
    exact
      helperForProposition_6_10_gradientProduct_globalRule
        (f := f) (g := g) hDiff

/- Proposition 6.11 (Derivative of a linear map composed with a differentiable
map): let E ⊆ ℝᵏ, let f : E → ℝⁿ be differentiable at x₀ ∈ E, and let
T : ℝⁿ → ℝᵐ be linear. Defining (Tf)(x) = T (f x), the map Tf is
differentiable at x₀, and D(Tf)(x₀) = T ∘ Df(x₀).

In Lean's `fderivWithin` setting, this selected-derivative identity needs
`UniqueDiffWithinAt` at `(E, x0)`. -/
#check (_root_.LinearMap.differentiableWithinAt_comp_and_fderivWithin :
    ∀
    {k n m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {x0 : EuclideanSpace ℝ (Fin k)}
    (hx0 : x0 ∈ E)
    (hf : DifferentiableWithinAt ℝ f E x0)
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hUnique : UniqueDiffWithinAt ℝ E x0),
    DifferentiableWithinAt ℝ (fun x => T (f x)) E x0 ∧
      fderivWithin ℝ (fun x => T (f x)) E x0 =
        (LinearMap.toContinuousLinearMap T).comp (fderivWithin ℝ f E x0))

/- Proposition 6.12 (Chain rule along a differentiable curve): let
`f : ℝⁿ → ℝᵐ` be differentiable and let `xⱼ : ℝ → ℝ` be differentiable for
`j = 1, …, n`. Define `γ(t) = (x₁(t), …, xₙ(t))`. Then `f ∘ γ` is
differentiable, and for every `t`,
`d/dt f(γ(t)) = Df(γ(t)) γ'(t) = ∑ⱼ xⱼ'(t) ∂f/∂xⱼ (γ(t))`. -/
#check (_root_.differentiable_comp_coordinate_curve :
    ∀
    {n m : ℕ}
    {f : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (hx : ∀ j : Fin n, Differentiable ℝ (x j)),
    let γ : ℝ → (Fin n → ℝ) := fun t j => x j t
    Differentiable ℝ (fun t => f (γ t)) ∧
      ∀ t : ℝ,
        deriv (fun s => f (γ s)) t = (fderiv ℝ f (γ t)) (deriv γ t) ∧
          (fderiv ℝ f (γ t)) (deriv γ t) =
            ∑ j : Fin n, (deriv (x j) t) •
              (fderiv ℝ f (γ t)) (Pi.single j (1 : ℝ)))

end Section04
end Chap06
