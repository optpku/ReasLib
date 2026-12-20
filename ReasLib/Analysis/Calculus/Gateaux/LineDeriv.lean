/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Gâteaux derivatives via within-set line derivatives

A continuous linear map is a Gâteaux derivative within a set when it gives
the line derivative in every direction, with the scalar parameter restricted
to the preimage of the set along that line. An ambient Fréchet derivative has
this property on any set, and on an open set the two derivatives agree when
both exist at a point of the set.

For real normed spaces the line derivative formulation also gives rules for
subtracting a continuous linear map and postcomposing with one.
-/

@[expose] public section

section

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A continuous linear map `A` is a Gâteaux derivative of `f` within `D` at `x` when
the within-set line derivative in every direction `d` is `A d`.
The scalar derivative is taken at zero within the preimage of `D` under `t ↦ x + t • d`. -/
def IsGateauxDerivativeWithinAt
    (D : Set E)
    (f : E → G)
    (x : E)
    (A : E →L[𝕜] G) : Prop :=
  ∀ d : E, HasLineDerivWithinAt 𝕜 f (A d) D x d

/-- A given Gâteaux derivative within a set is equivalent to the corresponding
within-set line derivative formula in every direction. -/
theorem IsGateauxDerivativeWithinAt.iff_forall_hasLineDerivWithinAt
    {D : Set E}
    {f : E → G}
    {x : E}
    {A : E →L[𝕜] G} :
    IsGateauxDerivativeWithinAt 𝕜 D f x A ↔
      ∀ d : E, HasLineDerivWithinAt 𝕜 f (A d) D x d :=
  Iff.rfl

/-- The function `f` is Gâteaux differentiable on the open domain `D` at `x` when
`D` is open, `x ∈ D`, and one continuous linear map gives all line derivatives of
`f` within `D` at `x`. -/
def GateauxDifferentiableOnOpenAt
    (D : Set E)
    (f : E → G)
    (x : E) : Prop :=
  IsOpen D ∧ x ∈ D ∧ ∃ A : E →L[𝕜] G, IsGateauxDerivativeWithinAt 𝕜 D f x A

/-- Gâteaux differentiability on an open domain is equivalent to openness of the domain,
membership of the point, and existence of a Gâteaux derivative within the domain. -/
theorem gateauxDifferentiableOnOpenAt_iff
    {D : Set E}
    {f : E → G}
    {x : E} :
    GateauxDifferentiableOnOpenAt 𝕜 D f x ↔
      IsOpen D ∧
        x ∈ D ∧
        ∃ A : E →L[𝕜] G,
          IsGateauxDerivativeWithinAt 𝕜 D f x A :=
  Iff.rfl

end

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- An ambient Fréchet derivative gives the same directional derivatives within any set. -/
theorem HasFDerivAt.isGateauxDerivativeWithinAt
    {F : E → G} {A : E →L[𝕜] G} {x : E}
    (hF : HasFDerivAt F A x) (D : Set E) :
    IsGateauxDerivativeWithinAt 𝕜 D F x A := by
  intro d
  exact (hF.hasLineDerivAt d).hasLineDerivWithinAt D

/-- Fréchet differentiability at a point of an open set implies Gâteaux differentiability
on that set at the same point, with the same continuous linear derivative. -/
theorem gateauxDifferentiableWithinAt_of_hasFDerivAt
    {D : Set E} {F : E → G} {A : E →L[𝕜] G} {x : E}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hF : HasFDerivAt F A x) :
    GateauxDifferentiableOnOpenAt 𝕜 D F x := by
  -- Package the Fréchet derivative together with its induced line derivatives.
  exact ⟨hD_open, hx, A, hF.isGateauxDerivativeWithinAt D⟩

/-- A Fréchet derivative and a Gâteaux derivative within an open set agree at each
point of the set where both derivatives exist. -/
theorem gateauxDerivative_eq_fderiv
    {D : Set E} {F : E → G} {A B : E →L[𝕜] G} {x : E}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hGateaux : IsGateauxDerivativeWithinAt 𝕜 D F x B)
    (hF : HasFDerivAt F A x) :
    A = B := by
  -- Compare both derivatives on each direction and use uniqueness of the 1D derivative.
  ext d
  exact HasLineDerivAt.unique (hF.hasLineDerivAt d)
    ((hGateaux d).hasLineDerivAt (hD_open.mem_nhds hx))

end

section

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Subtracting a fixed continuous linear map from a function subtracts that map
from its Gâteaux derivative within the same set. -/
lemma isGateauxDerivativeWithinAt_sub_clm
    {D : Set E} {F : E → G} {F' : E → E →L[ℝ] G} {z : E}
    (A : E →L[ℝ] G)
    (hGateaux : IsGateauxDerivativeWithinAt ℝ D F z (F' z)) :
    IsGateauxDerivativeWithinAt ℝ D (fun w ↦ F w - A w) z (F' z - A) := by
  intro d
  -- Subtract the fixed linear model once at the line-derivative level.
  exact (hGateaux d).sub (A.hasFDerivWithinAt.hasLineDerivWithinAt d)

/-- Postcomposing a function with a continuous linear map postcomposes its
Gâteaux derivative within the same set by that map. -/
lemma isGateauxDerivativeWithinAt_comp_clm
    {D : Set E} {F : E → G} {A : E →L[ℝ] G} {z : E}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : G →L[ℝ] H)
    (hGateaux : IsGateauxDerivativeWithinAt ℝ D F z A) :
    IsGateauxDerivativeWithinAt ℝ D (fun w ↦ L (F w)) z (L.comp A) := by
  intro d
  exact L.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hGateaux d)

end
