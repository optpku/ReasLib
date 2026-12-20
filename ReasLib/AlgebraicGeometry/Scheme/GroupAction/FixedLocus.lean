/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Over

/-!
# Scheme-theoretic fixed loci of group actions

Fixed loci are diagonal–graph pullbacks. A commutative action restricts to an action on each
fixed locus.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GroupAction.FixedLocus

/-- The graph of an action automorphism, with the identity as its second component. -/
def graph {S : Scheme.{u}} {G : Type u} [Group G] {X : Over S}
    (ρ : G →* Aut X) (g : G) : X ⟶ X ⨯ X :=
  prod.lift (ρ g).asIso.hom (𝟙 X)

/-- The scheme-theoretic fixed locus is the pullback of the diagonal and the action graph. -/
def fixedLocus {S : Scheme.{u}} {G : Type u} [Group G] {X : Over S}
    (ρ : G →* Aut X) (g : G) : Over S :=
  pullback (diag X) (graph ρ g)

/-- The first projection from the fixed locus to the scheme on which the group acts. -/
def inclusion {S : Scheme.{u}} {G : Type u} [Group G] {X : Over S}
    (ρ : G →* Aut X) (g : G) : fixedLocus ρ g ⟶ X :=
  pullback.fst (diag X) (graph ρ g)

/-- The action morphism from the coproduct of copies of the acting scheme. -/
def action {S : Scheme.{u}} {G : Type u} [Group G] {X : Over S}
    (ρ : G →* Aut X) : (∐ fun _ : G ↦ X) ⟶ X :=
  Limits.Sigma.desc fun g ↦ (ρ g).asIso.hom

end AlgebraicGeometry.Scheme.GroupAction.FixedLocus
