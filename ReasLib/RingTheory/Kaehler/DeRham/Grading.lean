/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Graded.HomogeneousMap
public import ReasLib.RingTheory.Kaehler.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading on the de Rham complex of a graded ring

This file defines the homogeneous pieces of Kähler differentials and higher relative forms for a
graded algebra. It also records compatibility with the de Rham differential and wedge product.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v

namespace KaehlerDifferential.DeRham.Grading

variable {G : Type v} [DecidableEq G] [AddCommMonoid G]
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜]

/-- The degree-`g` submodule of `Ω[A⁄R]`, spanned by the forms `a₀ • D R A a₁` whose
coefficient and differentiated input are homogeneous of degrees summing to `g`. -/
def onePiece (g : G) : Submodule R Ω[A⁄R] :=
  Submodule.span R {ω | ∃ (g₀ g₁ : G) (a₀ a₁ : A),
    a₀ ∈ 𝒜 g₀ ∧ a₁ ∈ 𝒜 g₁ ∧ g₀ + g₁ = g ∧
      ω = a₀ • KaehlerDifferential.D R A a₁}

/-- The degree-`g` submodule of relative `p`-forms, spanned by homogeneous basic forms whose
coefficient degree plus the degrees of their differential inputs is `g`. -/
def piece (p : ℕ) (g : G) : Submodule R (term R A p) :=
  Submodule.span R {ω | ∃ (g₀ : G) (gs : Fin p → G) (a₀ : A) (a : Fin p → A),
    a₀ ∈ 𝒜 g₀ ∧ (∀ i, a i ∈ 𝒜 (gs i)) ∧
      g₀ + ∑ i, gs i = g ∧ ω = basic R A p a₀ a}

/-- The underlying function of the canonical comparison from presented one-forms to Kähler
differentials. -/
def toOneFormFun (x : term R A 1) : Ω[A⁄R] :=
  toExterior R A 1 x

end KaehlerDifferential.DeRham.Grading
