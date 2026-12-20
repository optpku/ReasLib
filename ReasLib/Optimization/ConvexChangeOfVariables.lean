/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function

/-!
# Nonlinear changes of variables for convex minimization

An invertible change of variables `u` transports a global minimizer `uStar` of
a convex potential `φ` to a global minimizer `u.symm uStar` of `φ ∘ u`.
On the sublevel set through the image of the starting point, the module records
differentiability of the inverse and attained bounds on its derivative norm
and on the distance to `uStar`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004),
  Chapter 4.
-/

@[expose] public section

noncomputable section

universe u

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonlinear transformation of a convex objective consists of an invertible change of
variables `u`, a globally convex potential `φ`, a starting point `x₀`, and a chosen global
minimizer `u*` of `φ`. The inverse is differentiable on the weak sublevel of `φ` through
`u x₀`, where `σ` and `D` are the attained maxima of the ordinary inverse derivative norm
and the distance to `u*`, respectively. The transformed objective is `φ ∘ u` with
transported minimizer `u.symm u*`. -/
def NonlinearConvexTransformation : Type u :=
  {data : (E ≃ E) × (E → ℝ) × E × E × ℝ × ℝ //
    let u := data.1
    let φ := data.2.1
    let x0 := data.2.2.1
    let uStar := data.2.2.2.1
    let sigma := data.2.2.2.2.1
    let D := data.2.2.2.2.2
    ConvexOn ℝ Set.univ φ ∧
      (∀ {z : E}, z ∈ φ ⁻¹' Set.Iic (φ (u x0)) → DifferentiableAt ℝ u.symm z) ∧
      IsMinOn φ Set.univ uStar ∧
      IsGreatest ((fun z : E ↦ ‖fderiv ℝ u.symm z‖) '' (φ ⁻¹' Set.Iic (φ (u x0)))) sigma ∧
      IsGreatest ((fun z : E ↦ ‖z - uStar‖) '' (φ ⁻¹' Set.Iic (φ (u x0)))) D}

namespace NonlinearConvexTransformation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Construct a nonlinear convex transformation from its change of variables, convex
potential, starting point, inverse differentiability, chosen minimizer, and attained maxima
on the controlling sublevel. -/
def mk (u : E ≃ E) (φ : E → ℝ) (x0 : E) (φ_convex : ConvexOn ℝ Set.univ φ)
    (u_symm_differentiableAt_controllingLevelSet :
      ∀ {z : E}, z ∈ φ ⁻¹' Set.Iic (φ (u x0)) → DifferentiableAt ℝ u.symm z)
    (uStar : E) (isMinOn_uStar : IsMinOn φ Set.univ uStar) (sigma : ℝ)
    (sigma_isGreatest :
      IsGreatest ((fun z : E ↦ ‖fderiv ℝ u.symm z‖) '' (φ ⁻¹' Set.Iic (φ (u x0)))) sigma)
    (D : ℝ)
    (D_isGreatest :
      IsGreatest ((fun z : E ↦ ‖z - uStar‖) '' (φ ⁻¹' Set.Iic (φ (u x0)))) D) :
    NonlinearConvexTransformation E :=
  ⟨(u, φ, x0, uStar, sigma, D),
    ⟨φ_convex, fun {_} hz ↦ u_symm_differentiableAt_controllingLevelSet hz,
      isMinOn_uStar, sigma_isGreatest, D_isGreatest⟩⟩

/-- The nonlinear change of variables. -/
def u (problem : NonlinearConvexTransformation E) : E ≃ E :=
  (Subtype.val problem).1

/-- The convex potential. -/
def φ (problem : NonlinearConvexTransformation E) : E → ℝ :=
  (Subtype.val problem).2.1

/-- The starting point that determines the controlling sublevel. -/
def x0 (problem : NonlinearConvexTransformation E) : E :=
  (Subtype.val problem).2.2.1

/-- The potential is convex on the whole space. -/
theorem φ_convex (problem : NonlinearConvexTransformation E) :
    ConvexOn ℝ Set.univ problem.φ :=
  (Subtype.property problem).1

/-- The inverse change of variables is differentiable at every point of the controlling
sublevel of the potential. -/
theorem u_symm_differentiableAt_controllingLevelSet (problem : NonlinearConvexTransformation E)
    {z : E} (hz : z ∈ problem.φ ⁻¹' Set.Iic (problem.φ (problem.u problem.x0))) :
    DifferentiableAt ℝ problem.u.symm z :=
  (Subtype.property problem).2.1 hz

/-- The chosen global minimizer of the potential. -/
def uStar (problem : NonlinearConvexTransformation E) : E :=
  (Subtype.val problem).2.2.2.1

/-- The chosen point minimizes the potential globally. -/
theorem isMinOn_uStar (problem : NonlinearConvexTransformation E) :
    IsMinOn problem.φ Set.univ problem.uStar :=
  (Subtype.property problem).2.2.1

/-- The maximum of the ordinary inverse derivative norm on the controlling sublevel. -/
def sigma (problem : NonlinearConvexTransformation E) : ℝ :=
  (Subtype.val problem).2.2.2.2.1

/-- The supplied value `σ` is the attained maximum of the ordinary inverse derivative norm
on the controlling sublevel. -/
theorem sigma_isGreatest (problem : NonlinearConvexTransformation E) :
    IsGreatest
      ((fun z : E ↦ ‖fderiv ℝ problem.u.symm z‖) ''
        (problem.φ ⁻¹' Set.Iic (problem.φ (problem.u problem.x0))))
      problem.sigma :=
  (Subtype.property problem).2.2.2.1

/-- The maximum distance from the chosen minimizer on the controlling sublevel. -/
def D (problem : NonlinearConvexTransformation E) : ℝ :=
  (Subtype.val problem).2.2.2.2.2

/-- The supplied value `D` is the attained maximum of the distance from the chosen minimizer
on the controlling sublevel. -/
theorem D_isGreatest (problem : NonlinearConvexTransformation E) :
    IsGreatest
      ((fun z : E ↦ ‖z - problem.uStar‖) ''
        (problem.φ ⁻¹' Set.Iic (problem.φ (problem.u problem.x0))))
      problem.D :=
  (Subtype.property problem).2.2.2.2

/-- The transformed objective `f(x) = φ(u(x))`. -/
def objective (problem : NonlinearConvexTransformation E) : E → ℝ :=
  problem.φ ∘ problem.u

/-- Evaluating the transformed objective recovers `φ (u x)`. -/
@[simp] theorem objective_apply (problem : NonlinearConvexTransformation E) (x : E) :
    problem.objective x = problem.φ (problem.u x) :=
  rfl

/-- The inverse map `u⁻¹` is differentiable on the controlling level set
`φ ⁻¹' Set.Iic (φ (u x₀))`. -/
theorem u_symm_differentiableOn_controllingLevelSet
    (problem : NonlinearConvexTransformation E) :
    DifferentiableOn ℝ problem.u.symm
      (problem.φ ⁻¹' Set.Iic (problem.φ (problem.u problem.x0))) := by
  intro z hz
  exact (problem.u_symm_differentiableAt_controllingLevelSet hz).differentiableWithinAt

/-- On the controlling level set, the ordinary derivative norm of `u⁻¹` is bounded by `σ`. -/
theorem norm_fderiv_u_symm_le_sigma
    (problem : NonlinearConvexTransformation E)
    {z : E}
    (hz : z ∈ (problem.φ ⁻¹' Set.Iic (problem.φ (problem.u problem.x0)))) :
    ‖fderiv ℝ problem.u.symm z‖ ≤ problem.sigma := by
  exact
    problem.sigma_isGreatest.2
      (Set.mem_image_of_mem (fun z : E ↦ ‖fderiv ℝ problem.u.symm z‖) hz)

/-- Every point of the controlling level set lies at distance at most `D` from `u*`. -/
theorem norm_sub_uStar_le_D
    (problem : NonlinearConvexTransformation E)
    {z : E}
    (hz : z ∈ (problem.φ ⁻¹' Set.Iic (problem.φ (problem.u problem.x0)))) :
    ‖z - problem.uStar‖ ≤ problem.D := by
  exact problem.D_isGreatest.2 (Set.mem_image_of_mem (fun z : E ↦ ‖z - problem.uStar‖) hz)

/-- The point `x* = u⁻¹(u*)` corresponding to the chosen minimizer `u*` of `φ`. -/
def xStar (problem : NonlinearConvexTransformation E) : E :=
  problem.u.symm problem.uStar

/-- The point `x* = u⁻¹(u*)` is a global minimizer of the transformed objective `f = φ ∘ u`. -/
theorem isMinOn_xStar (problem : NonlinearConvexTransformation E) :
    IsMinOn problem.objective Set.univ problem.xStar := by
  have hphi : IsMinOn problem.φ Set.univ (problem.u problem.xStar) := by
    simpa [xStar] using problem.isMinOn_uStar
  simpa [objective] using hphi.preimage problem.u

end NonlinearConvexTransformation
