/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.StrongConvex

/-!
# Quadratic growth after a linear perturbation

Adding a linear functional to a strongly convex objective preserves its
modulus. At a minimizer `v` of the perturbed objective on the feasible set,
the original difference `f x - f v` plus the perturbation on `x - v`
is bounded below by `(μ / 2) * ‖x - v‖²`. The module gives the bound for
a real linear functional and for an inner product with a fixed vector.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 6.
-/

public section

universe u

namespace StrongConvexOn

/-- If `f` is `μ`-strongly convex on `Q` and `v ∈ Q` minimizes `f + ℓ` on `Q` for a real linear
functional `ℓ`, then at each `x ∈ Q` the value `f x + ℓ (x - v)` is at least
`f v + (μ / 2) * ‖x - v‖ ^ 2`. The perturbed objective has the same strong-convexity modulus
because the linear term is convex, so the bound follows from quadratic growth at `v`. -/
theorem quadratic_growth_of_isMinOn_add_linear
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {μ : ℝ} {v x : E}
    (h : StrongConvexOn Q μ f) (ℓ : E →ₗ[ℝ] ℝ) (hv_mem : v ∈ Q)
    (hv : IsMinOn (fun y ↦ f y + ℓ y) Q v) (hx : x ∈ Q) :
    f x + ℓ (x - v) ≥ f v + (μ / 2) * ‖x - v‖ ^ (2 : ℕ) := by
  have hperturbed : StrongConvexOn Q μ (fun y ↦ ℓ y + f y) :=
    h.add_convexOn (ℓ.convexOn h.1)
  have hv' : IsMinOn (fun y ↦ ℓ y + f y) Q v := by
    simpa only [add_comm] using hv
  have hgrowth := hperturbed.quadratic_growth_of_isMinOn_of_mem hv_mem hv' x hx
  rw [map_sub]
  linarith

/-- If `Ψ` is `σΨ`-strongly convex on `Q` and the feasible point `v_t` minimizes the affine
perturbation `y ↦ Ψ y + ⟪g, y⟫` over `Q`, then each `x ∈ Q` satisfies the strengthened
variational inequality `Ψ x + ⟪g, x - v_t⟫ ≥ Ψ v_t + (σΨ / 2) * ‖x - v_t‖ ^ 2`. -/
theorem quadratic_growth_of_isMinOn_add_inner
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {Ψ : E → ℝ} {σΨ : ℝ} {g v_t x : E}
    (hΨ_strong : StrongConvexOn Q σΨ Ψ) (hv_t_mem : v_t ∈ Q)
    (hv_t : IsMinOn (fun y ↦ Ψ y + inner ℝ g y) Q v_t) (hx : x ∈ Q) :
    Ψ x + inner ℝ g (x - v_t) ≥ Ψ v_t + (σΨ / 2) * ‖x - v_t‖ ^ (2 : ℕ) :=
  hΨ_strong.quadratic_growth_of_isMinOn_add_linear (innerSL ℝ g).toLinearMap hv_t_mem hv_t hx

end StrongConvexOn
