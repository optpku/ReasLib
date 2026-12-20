/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Over
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation
public import ReasLib.AlgebraicGeometry.Scheme.EtaleEquivalenceRelation

/-!
# Coproduct relations from abstract group automorphisms

This module records the pre-relation `R = ∐_G U` associated to a homomorphism
`G →* Aut U` of an abstract group into automorphisms of a scheme `U` over `S`,
together with the residue-field freeness hypothesis used to obtain an étale
equivalence relation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- The coproduct `R = ∐_{g : G} U` of copies of `U` indexed by `G`, taken in `Over S`. -/
def relationOver {S : Scheme.{u}} (U : Over S) (G : Type u) : Over S :=
  ∐ fun _ : G ↦ U

/-- The morphism `j : R ⟶ U ⨯ U` sending the `g`-summand by `(g(x), x)`, i.e. the
product lift of `(ρ g).asIso.hom` and `𝟙 U`. -/
def relationHom {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : relationOver U G ⟶ U ⨯ U :=
  Sigma.desc fun g ↦ prod.lift (ρ g).asIso.hom (𝟙 U)

/-- The pre-relation on `U` over `S` with source `R = ∐_G U` and defining map
`j : R ⟶ U ⨯ U`, `(g, x) ↦ (g(x), x)`. -/
def ofAut {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : PreRelation U :=
  ofHom (relationHom ρ)

/-- The endomorphism of `κ(u)` induced by an automorphism that fixes the point `u`. -/
def residueFieldAut {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) (g : G) {u : U.left} (hu : (ρ g).asIso.hom.left u = u) :
    U.left.residueField u ⟶ U.left.residueField u :=
  (U.left.residueFieldCongr hu.symm).hom ≫ (ρ g).asIso.hom.left.residueFieldMap u

/-- An action is residue-field free if every non-identity element fixing a point of `U`
induces a nontrivial automorphism of its residue field. -/
@[mk_iff]
class IsResidueFieldFree {S : Scheme.{u}} {U : Over S} {G : Type u} [Group G]
    (ρ : G →* Aut U) : Prop where
  /-- A non-identity group element fixing `u` acts nontrivially on `κ(u)`. -/
  residueFieldAut_ne_id :
    ∀ (u : U.left) (g : G), g ≠ 1 → ∀ (hu : (ρ g).asIso.hom.left u = u),
      residueFieldAut ρ g hu ≠ 𝟙 (U.left.residueField u)

end AlgebraicGeometry.Scheme.PreRelation
