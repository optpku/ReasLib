/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Adjunction.Mapping

/-!
# Pseudofunctorial action on bicategorical adjunctions

Assembly and computation rules for the pseudofunctor induced on bicategories
of adjunctions.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
namespace Pseudofunctor

universe wC vC uC wD vD uD

variable {B : Type u} [Bicategory.{w, v} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

section MapAdjunctionsImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- Extensionality for prelax functors, including their dependent morphism actions. -/
private theorem prelax_ext (F G : PrelaxFunctor B C)
    (ho : F.obj = G.obj) (hm : HEq (@F.map) (@G.map))
    (h₂ : HEq (@F.map₂) (@G.map₂)) : F = G := by
  rcases F with ⟨⟨⟨_, _⟩, _⟩, _, _⟩
  rcases G with ⟨⟨⟨_, _⟩, _⟩, _, _⟩
  cases ho
  cases hm
  cases h₂
  rfl

/-- Extensionality for pseudofunctors once all their data agree. -/
private theorem pseudofunctor_ext (F G : B ⥤ᵖ C)
    (hp : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hi : HEq F.mapId G.mapId) (hc : HEq (@F.mapComp) (@G.mapComp)) : F = G := by
  cases F
  cases G
  cases hp
  cases hi
  cases hc
  rfl

/-- Isomorphisms with equal endpoints agree heterogeneously when their forward cells do. -/
private theorem iso_hext {E : Type*} [Category E] {a b a' b' : E}
    (e : a ≅ b) (e' : a' ≅ b') (ha : a = a') (hb : b = b')
    (hh : HEq e.hom e'.hom) : HEq e e' := by
  cases ha
  cases hb
  exact heq_of_eq (Iso.ext (eq_of_heq hh))

/-- A mate pair with transported endpoints is determined by its left component. -/
private theorem hom₂_hext {a b : Bicategory.Adj B} {f g f' g' : a ⟶ b}
    (η : f ⟶ g) (θ : f' ⟶ g') (hf : f = f') (hg : g = g')
    (hl : HEq η.τl θ.τl) : HEq η θ := by
  cases hf
  cases hg
  exact heq_of_eq (Bicategory.Adj.hom₂_ext (eq_of_heq hl))

end Implementation

section MapAdjComposition

variable {D : Type uD} [Bicategory.{wD, vD} D]

end MapAdjComposition

/- Data audit (mathlib 4.32): `mapAdj` stores mapped objects, both adjoint `1`-morphisms,
both mate components, and both directions of the identity and composition comparisons
explicitly. Its `sorryAx` is confined to Prop-valued mate and pseudofunctor coherence fields;
no adjunction, mate component, or comparison cell is selected from an existence witness. -/

end MapAdjunctionsImplementation

end Pseudofunctor

end CategoryTheory
