/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict pseudofunctor lifts to full subbicategories

The generic lift is owned here because its only nontrivial input is an
objectwise membership proof.  The hom-wise local-equivalence facts for
property implications are isolated in a sibling module.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v'

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {P : ObjectProperty D}

section

namespace Implementation

/-- The object, `1`-morphism, and `2`-morphism action of a strict pseudofunctor lifted to a
full subbicategory. -/
private def liftPrelaxStruct {A : Type u'} [Bicategory.{w', v'} A]
    (G : StrictPseudofunctor A D) (obj_mem : ∀ X : A, P (G.obj X)) :
    PrelaxFunctorStruct A P.FullSubbicategory where
  obj := fun X ↦ mk P (G.obj X) (obj_mem X)
  map := fun f ↦ Bicategory.InducedBicategory.mkHom (G.map f)
  map₂ := fun η ↦ Bicategory.InducedBicategory.mkHom₂ (G.map₂ η)

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`; the underlying equality is
`G.map₂_id f`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`; the underlying equality is
`G.map₂_comp η θ`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom_ext`; the underlying equality is
`G.map_id X`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom_ext`; the underlying equality is
`G.map_comp f g`. -/

/- Proof strategy: combine `liftMapComp G obj_mem (𝟙 X) f` with
`liftMapId G obj_mem X`. -/

/- Proof strategy: combine `liftMapComp G obj_mem f (𝟙 Y)` with
`liftMapId G obj_mem Y`. -/

/- Proof strategy: apply `liftMapComp` twice to the left-associated composite. -/

/- Proof strategy: use the symmetric forms of `liftMapComp` twice. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`, then use the corresponding
whiskering coherence of `G`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`, then use the corresponding
whiskering coherence of `G`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`, then use the left-unitor
coherence of `G`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`, then use the right-unitor
coherence of `G`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`, then use the associator
coherence of `G`. -/

end Implementation

end

end FullSubbicategory

end ObjectProperty

end CategoryTheory
