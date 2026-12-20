/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.LineDeriv.Iterated
public import ReasLib.Analysis.Calculus.Gradient.LineDeriv
public import ReasLib.Analysis.Calculus.Gradient.Hessian
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Directional derivatives, gradients, and Hessians

The first directional derivative pairs the gradient with the direction under differentiability.
At a twice continuously differentiable point the second directional derivative is the Hessian
quadratic form in that direction.
-/

open scoped Gradient

public section

noncomputable section

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Differentiating the directional slice at `t` is the line
derivative of `f` at `x + t • u` along the same direction. -/
private theorem deriv_directionalSlice_eq_lineDeriv_shift
    (f : H → ℝ) (x u : H) (t : ℝ) :
    deriv (directionalSlice f x u) t = lineDeriv ℝ f (x + t • u) u := by
  -- Recenter the scalar slice so the derivative is taken at zero on the shifted affine line.
  calc
    deriv (directionalSlice f x u) t
        = deriv (fun s : ℝ ↦ directionalSlice f x u (s + t)) 0 := by
            simpa using (deriv_comp_add_const (directionalSlice f x u) t 0).symm
    _ = lineDeriv ℝ f (x + t • u) u := by
      unfold lineDeriv
      congr 1
      funext s
      simp only [directionalSlice, add_smul]
      rw [add_comm (s • u) (t • u), ← add_assoc]

/-- The second directional derivative is the derivative at `0` of
the shifted line-derivative profile. -/
private theorem secondDirectionalDerivative_eq_deriv_lineDerivProfile
    (f : H → ℝ) (x u : H) :
    secondDirectionalDerivative f x u = deriv (fun t : ℝ ↦ lineDeriv ℝ f (x + t • u) u) 0 := by
  -- Rewrite the second iterated derivative through the first derivative of the directional slice.
  rw [secondDirectionalDerivative, iteratedDeriv_succ, iteratedDeriv_one]
  congr 1
  funext t
  exact deriv_directionalSlice_eq_lineDeriv_shift f x u t

/-- At an interior point of `Q`, the affine line in any fixed direction stays in
`interior Q` for all parameters sufficiently close to zero. -/
theorem lineMap_eventually_mem_interior
    {Q : Set H} {x : H} (hx : x ∈ interior Q) (u : H) :
    ∀ᶠ t : ℝ in nhds (0 : ℝ), x + t • u ∈ interior Q := by
  have hline : Continuous (fun t : ℝ ↦ x + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hline.continuousAt.eventually_mem
    (isOpen_interior.mem_nhds (by simpa only [zero_smul, add_zero] using hx))

variable [CompleteSpace H]

/-- If `f` is differentiable at the shifted base point, then the
derivative of the directional slice is the gradient pairing with the fixed direction. -/
private theorem deriv_directionalSlice_eq_gradientPairing_shift
    {f : H → ℝ} {x u : H} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • u)) :
    deriv (directionalSlice f x u) t = inner ℝ (∇ f (x + t • u)) u := by
  -- Rewrite the slice derivative as a line derivative, then use the gradient owner formula.
  calc
    deriv (directionalSlice f x u) t = lineDeriv ℝ f (x + t • u) u := by
      exact deriv_directionalSlice_eq_lineDeriv_shift f x u t
    _ = inner ℝ (∇ f (x + t • u)) u :=
      DifferentiableAt.lineDeriv_eq_inner_gradient f (x + t • u) u hf

/-- Differentiating the gradient pairing along an affine line gives
the Hessian quadratic form at the base point. -/
private theorem gradientPairingAlongAffineLine_hasDerivAt
    {f : H → ℝ} {x u : H} (hgrad : DifferentiableAt ℝ (∇ f) x) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (∇ f (x + t • u)) u)
      (inner ℝ u (hessian f x u)) 0 := by
  have hLine :
      HasDerivAt (fun t : ℝ ↦ ∇ f (x + t • u))
        ((hessian f x) u) 0 := by
    -- Differentiate the gradient field along the affine line.
    simpa only [hessian_def, HasLineDerivAt] using hgrad.hasFDerivAt.hasLineDerivAt u
  have hu : HasDerivAt (fun _ : ℝ ↦ u) 0 0 := hasDerivAt_const 0 u
  -- Pair the differentiated gradient with the fixed direction `u`.
  rw [← real_inner_comm u (hessian f x u)]
  simpa only [inner_zero_right, zero_add] using hLine.inner ℝ hu

/-- The repeated second Fréchet derivative evaluated on `u` matches
the Hessian quadratic form at a `C²` point. -/
private theorem iteratedFDerivTwo_eq_hessian_quadratic_form
    {f : H → ℝ} {x u : H} (_hcont : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x (fun _ ↦ u) = inner ℝ u (hessian f x u) := by
  have htuple : (![u, u] : Fin 2 → H) = fun _ ↦ u := by
    funext i
    fin_cases i <;> rfl
  rw [← real_inner_comm u (hessian f x u), hessian_apply_inner, htuple]

/-- If `f` is `C²` at `x`, then the second directional derivative equals the Hessian quadratic
form in the direction `u`. -/
theorem secondDirectionalDerivative_eq_hessian_quadratic_form
    {f : H → ℝ} {x u : H} (hcont : ContDiffAt ℝ 2 f x) :
    secondDirectionalDerivative f x u = inner ℝ u (hessian f x u) := by
  have hcont₀ : ContDiffAt ℝ (2 : ℕ) f (x + (0 : ℝ) • u) := by
    simpa only [Nat.cast_ofNat, zero_smul, add_zero] using hcont
  calc
    secondDirectionalDerivative f x u = iteratedFDeriv ℝ 2 f x (fun _ ↦ u) := by
      unfold secondDirectionalDerivative directionalSlice
      simpa only [zero_smul, add_zero] using
        (ReasLib.iteratedDeriv_comp_add_smul (n := 2) (t := 0) hcont₀)
    _ = inner ℝ u (hessian f x u) := iteratedFDerivTwo_eq_hessian_quadratic_form hcont

/-- At a `C³` point of a real scalar field, the first three derivatives of its
directional slice at zero are the gradient pairing, the Hessian quadratic form, and the
third directional derivative. -/
theorem directionalSliceDerivativesAtZero_eq_ambientOwners
    {F : H → ℝ} {x u : H} (hFx : ContDiffAt ℝ 3 F x) :
    deriv (directionalSlice F x u) 0 = inner ℝ (∇ F x) u ∧
      iteratedDeriv 2 (directionalSlice F x u) 0 = inner ℝ u (hessian F x u) ∧
      iteratedDeriv 3 (directionalSlice F x u) 0 = thirdDirectionalDerivative F x u := by
  have hdiff : DifferentiableAt ℝ F x := hFx.differentiableAt (by norm_num)
  refine ⟨?_, ?_, rfl⟩
  · rw [← lineDeriv_eq_deriv_directionalSlice]
    exact DifferentiableAt.lineDeriv_eq_inner_gradient F x u hdiff
  · exact secondDirectionalDerivative_eq_hessian_quadratic_form (hFx.of_le (by norm_num))

/-- If `f` is `C²` at `g x`, then the Hessian quadratic form of its continuous affine
pullback `f ∘ g` at `x` along `u` equals that of `f` at `g x` along `g.contLinear u`. -/
theorem hessianQuadraticForm_comp_affine
    {E : Type u} {E₁ : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E) (hf : ContDiffAt ℝ 2 f (g x)) :
    inner ℝ u (hessian (f ∘ g) x u) =
      inner ℝ (g.contLinear u) (hessian f (g x) (g.contLinear u)) := by
  have hcomp : ContDiffAt ℝ 2 (f ∘ g) x := hf.comp x g.contDiff.contDiffAt
  calc
    inner ℝ u (hessian (f ∘ g) x u) = secondDirectionalDerivative (f ∘ g) x u :=
      (secondDirectionalDerivative_eq_hessian_quadratic_form hcomp).symm
    _ = secondDirectionalDerivative f (g x) (g.contLinear u) := by
      simp only [secondDirectionalDerivative, directionalSlice_comp_affine]
    _ = inner ℝ (g.contLinear u) (hessian f (g x) (g.contLinear u)) :=
      secondDirectionalDerivative_eq_hessian_quadratic_form hf

/-- On an open domain where `f` is `C³`, the first directional
derivative at `x ∈ dom` is the gradient pairing `⟪∇ f(x), u⟫`. -/
theorem lineDeriv_eq_inner_gradient_of_mem
    {dom : Set H} {f : H → ℝ} (hdom_open : IsOpen dom) (hcont : ContDiffOn ℝ 3 f dom)
    {x u : H} (hx : x ∈ dom) :
    lineDeriv ℝ f x u = inner ℝ (∇ f x) u := by
  have hcontAt : ContDiffAt ℝ 3 f x := hcont.contDiffAt (hdom_open.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ f x := hcontAt.differentiableAt (by norm_num)
  exact DifferentiableAt.lineDeriv_eq_inner_gradient f x u hdiff

/-- On an open domain where `f` is `C³`, the second directional
derivative at `x ∈ dom` is the Hessian quadratic form `⟪∇² f(x) u, u⟫`. -/
theorem secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem
    {dom : Set H} {f : H → ℝ} (hdom_open : IsOpen dom) (hcont : ContDiffOn ℝ 3 f dom)
    {x u : H} (hx : x ∈ dom) :
    secondDirectionalDerivative f x u = inner ℝ u (hessian f x u) := by
  have hcont₂ : ContDiffOn ℝ 2 f dom := by
    exact hcont.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  exact secondDirectionalDerivative_eq_hessian_quadratic_form
    (hcont₂.contDiffAt (hdom_open.mem_nhds hx))
