/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import ReasLib.Analysis.Calculus.IteratedDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-!
# Directional slices and iterated line derivatives

A directional slice restricts a real-valued function to an affine line. Its higher directional
derivatives are the iterated derivatives of that restriction at zero.
-/

public section

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional slice of `f` at `x` along `u` is the univariate function
`t ↦ f (x + t • u)`, from which the first, second, and third directional derivatives at `x` in
the direction `u` are taken at `t = 0`. -/
@[expose] def directionalSlice (f : E → ℝ) (x u : E) : ℝ → ℝ :=
  fun t ↦ f (x + t • u)

/-- The directional slice at parameter `t` evaluates `f` at `x + t • u`. -/
@[simp] theorem directionalSlice_apply (f : E → ℝ) (x u : E) (t : ℝ) :
    directionalSlice f x u t = f (x + t • u) := rfl

/-- The directional slice of a continuous affine pullback at `x` along `u` is the slice of
`f` at `g x` along the image direction `g.contLinear u`. -/
theorem directionalSlice_comp_affine
    {E : Type u} {E₁ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E) :
    directionalSlice (f ∘ g) x u = directionalSlice f (g x) (g.contLinear u) := by
  funext t
  simpa only [directionalSlice_apply, Function.comp_apply, vadd_eq_add, map_smul, add_comm] using
    congrArg f (g.map_vadd x (t • u))

/-- The first directional derivative at `x` along `u` is the derivative at
`0` of the directional slice `φ(x; ·)`. -/
@[simp] theorem lineDeriv_eq_deriv_directionalSlice (f : E → ℝ) (x u : E) :
    lineDeriv ℝ f x u = deriv (directionalSlice f x u) 0 := rfl

/-- The second directional derivative is the second iterated derivative at `0` of the directional
slice. -/
@[expose] def secondDirectionalDerivative (f : E → ℝ) (x u : E) : ℝ :=
  iteratedDeriv 2 (directionalSlice f x u) 0

/-- The third directional derivative is the third iterated derivative at `0` of the directional
slice. -/
@[expose] def thirdDirectionalDerivative (f : E → ℝ) (x u : E) : ℝ :=
  iteratedDeriv 3 (directionalSlice f x u) 0

/-- The third directional derivative of a continuous affine pullback `f ∘ g` at `x` along `u`
equals that of `f` at `g x` along `g.contLinear u`. -/
theorem thirdDirectionalDerivative_comp_affine
    {E : Type u} {E₁ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E) :
    thirdDirectionalDerivative (f ∘ g) x u =
      thirdDirectionalDerivative f (g x) (g.contLinear u) := by
  simp only [thirdDirectionalDerivative, directionalSlice_comp_affine]

/-- The third directional derivative is odd in the direction argument. -/
@[simp] theorem thirdDirectionalDerivative_neg (f : E → ℝ) (x u : E) :
    thirdDirectionalDerivative f x (-u) = -thirdDirectionalDerivative f x u := by
  rw [thirdDirectionalDerivative]
  have hs : directionalSlice f x (-u) = fun t ↦ directionalSlice f x u (-t) := by
    funext t
    simp [directionalSlice]
  rw [hs]
  calc
    iteratedDeriv 3 (fun t ↦ directionalSlice f x u (-t)) 0
      = (-1 : ℝ) ^ (3 : ℕ) * iteratedDeriv 3 (directionalSlice f x u) 0 := by
          simpa [smul_eq_mul] using
            (iteratedDeriv_comp_neg 3 (directionalSlice f x u) 0)
    _ = -thirdDirectionalDerivative f x u := by
      norm_num [thirdDirectionalDerivative]

/-- Affine lines in a real normed space differentiate to their
direction vector. -/
private theorem affineLineHasDerivAt
    (x u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
  -- Differentiate scalar multiplication first and then translate by the base point.
  simpa [one_smul] using ((hasDerivAt_id t).smul_const u).const_add x

/-- Affine lines have vanishing second iterated derivative. -/
theorem affineLineIteratedDerivTwo
    (x u : E) :
    iteratedDeriv 2 (fun s : ℝ ↦ x + s • u) = fun _ : ℝ ↦ (0 : E) := by
  -- Differentiate the affine line once to a constant, then differentiate that constant again.
  funext t
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (fun s : ℝ ↦ x + s • u) = fun _ : ℝ ↦ u := by
    funext s
    exact (affineLineHasDerivAt x u s).deriv
  rw [hderiv, deriv_const]

/-- Affine lines have vanishing third iterated derivative. -/
private theorem affineLineIteratedDerivThree
    (x u : E) :
    iteratedDeriv 3 (fun s : ℝ ↦ x + s • u) = fun _ : ℝ ↦ (0 : E) := by
  -- Once the second iterated derivative is zero, one more derivative stays zero.
  funext t
  rw [iteratedDeriv_succ, affineLineIteratedDerivTwo, deriv_const]

/-- For a `C³` function, the third directional derivative is the third Fréchet derivative of `f`
evaluated on the triple `(u, u, u)`. -/
theorem thirdDirectionalDerivative_eq_iteratedFDeriv
    {f : E → ℝ} {x u : E} (hf : ContDiffAt ℝ 3 f x) :
    thirdDirectionalDerivative f x u = iteratedFDeriv ℝ 3 f x (fun _ ↦ u) := by
  have hf₀ : ContDiffAt ℝ (3 : ℕ) f (x + (0 : ℝ) • u) := by
    simpa only [Nat.cast_ofNat, zero_smul, add_zero] using hf
  unfold thirdDirectionalDerivative directionalSlice
  simpa only [zero_smul, add_zero] using
    (ReasLib.iteratedDeriv_comp_add_smul (n := 3) (t := 0) hf₀)

/-- On an open domain where `f` is `C³`, the third directional
derivative at `x ∈ dom` is the third Fréchet derivative evaluated on `(u, u, u)`. -/
theorem thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem
    {dom : Set E} {f : E → ℝ} (hdom_open : IsOpen dom) (hcont : ContDiffOn ℝ 3 f dom)
    {x u : E} (hx : x ∈ dom) :
    thirdDirectionalDerivative f x u = iteratedFDeriv ℝ 3 f x (fun _ ↦ u) := by
  exact thirdDirectionalDerivative_eq_iteratedFDeriv (hcont.contDiffAt (hdom_open.mem_nhds hx))

/-- For a scalar function that is `C²` at `x`, the second directional derivative along `u`
is the second Fréchet derivative evaluated on `(u, u)`. -/
theorem secondDirectionalDerivative_eq_iteratedFDeriv
    {f : E → ℝ} {x u : E} (hf : ContDiffAt ℝ 2 f x) :
    secondDirectionalDerivative f x u = iteratedFDeriv ℝ 2 f x ![u, u] := by
  have hf₀ : ContDiffAt ℝ (2 : ℕ) f (x + (0 : ℝ) • u) := by
    simpa only [Nat.cast_ofNat, zero_smul, add_zero] using hf
  have hu : (fun _ : Fin 2 ↦ u) = ![u, u] := by
    ext i
    fin_cases i <;> rfl
  unfold secondDirectionalDerivative directionalSlice
  simpa only [zero_smul, add_zero, hu] using
    (ReasLib.iteratedDeriv_comp_add_smul (n := 2) (t := 0) hf₀)
