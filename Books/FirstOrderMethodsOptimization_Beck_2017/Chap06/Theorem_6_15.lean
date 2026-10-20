module

public import ReasLib.Analysis.Optimization.AffineProximal

noncomputable section

universe u v

open scoped InnerProduct Pointwise

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/- Helper for Theorem 6.15: the affine correction is a right inverse for `φ` on the codomain. -/
#check (affine_correction_apply : ∀
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W),
    φ (x + (α⁻¹ • φ.contLinear†) (z - φ x)) = z)

/- Helper for Theorem 6.15: the adjoint correction rescales squared norms by `α⁻¹`. -/
#check (adjoint_correction_norm_sq : ∀
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (y : W),
    ‖((α⁻¹ • φ.contLinear†) y)‖ ^ (2 : ℕ) = α⁻¹ * ‖y‖ ^ (2 : ℕ))

/- Helper for Theorem 6.15: each affine fiber splits orthogonally into the canonical adjoint
correction and a kernel residual. -/
#check (affine_fiber_norm_sq_split : ∀
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V),
    ‖u - x‖ ^ (2 : ℕ) =
      ‖((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) +
        ‖u - x - ((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ))

/- Helper for Theorem 6.15: the codomain quadratic term is `α` times the pullback quadratic term
on the canonical affine section. -/
#check (scaled_quadratic_on_affine_correction : ∀
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W),
    ((((1 / 2 : ℝ) * ‖z - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      (α : EReal) *
        (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal))

/- Helper for Theorem 6.15: on the canonical affine section, the codomain proximal objective is
exactly `α` times the pullback proximal objective. -/
#check (scaled_objective_on_correction : ∀
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W),
    proximal_objective ((α : EReal) • g) (φ x) z =
      (α : EReal) * proximal_objective (g ∘ φ) x
        (x + (α⁻¹ • φ.contLinear†) (z - φ x)))

/- Helper for Theorem 6.15: along any affine fiber, the scaled codomain objective is bounded above
by the pulled-back objective. -/
#check (scaled_objective_le_along_fiber : ∀
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V),
    proximal_objective ((α : EReal) • g) (φ x) (φ u) ≤
      (α : EReal) * proximal_objective (g ∘ φ) x u)

/- Helper for Theorem 6.15: a pullback proximal minimizer maps to a proximal minimizer of the
scaled codomain objective. -/
#check (pullback_minimizer_maps_to_scaled_minimizer : ∀
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V)
    (hu : u ∈ prox[g ∘ φ] x),
    φ u ∈ prox[(α : EReal) • g] (φ x))

/- Helper for Theorem 6.15: a pullback proximal minimizer coincides with the canonical affine
section over its image `φ u`. -/
#check (pullback_minimizer_eq_affine_correction : ∀
    (g : W → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V)
    (hu : u ∈ prox[g ∘ φ] x),
    u = x + (α⁻¹ • φ.contLinear†) (φ u - φ x))

/- Theorem 6.15: composition with a continuous affine mapping. For `f = g ∘ φ`, if
`φ.contLinear ∘L φ.contLinear† = α • 1` with `α > 0`, then the proximal set of `f` at `x` is the
image of the proximal set of `(α : EReal) • g` at `φ x` under the affine correction
`z ↦ x + α⁻¹ • φ.contLinear† (z - φ x)`.
This is the chapter's set-valued formulation of the textbook proximal-point identity. For this
bare minimizer-set equality, the semantically active hypothesis on `g` is properness: `g` must
avoid `⊥` and have nonempty effective domain, excluding the degenerate `g ≡ ⊤` case. The stronger
closedness and convexity parts of the textbook assumptions are still not used at this transport
level. -/
#check (proximal_mapping_precompose_continuousAffineMap : ∀
    (g : W → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V),
    prox[g ∘ φ] x =
      (fun z ↦ x + (α⁻¹ • φ.contLinear†) (z - φ x)) ''
        prox[(α : EReal) • g] (φ x))

end
