/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.ColimitCocone.Morphism
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Morphisms between Explicit Colimits of Discrete Families

For discrete diagrams, a family of component maps is already a natural transformation. This
leaf packages that conversion once and exposes the induced map between arbitrary explicit
coproduct cocones, independently of the indexing type.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u u'

namespace CategoryTheory.Limits.ColimitCocone.Discrete

variable {I : Type u}
variable {C : Type u'} [Category.{v} C]

/-- The map between explicit colimits of two discrete families induced by component maps. -/
def map {F G : I → C}
    (P : ColimitCocone (CategoryTheory.Discrete.functor F))
    (Q : ColimitCocone (CategoryTheory.Discrete.functor G))
    (f : ∀ i : I, F i ⟶ G i) : P.cocone.pt ⟶ Q.cocone.pt :=
  ColimitCocone.map P Q (CategoryTheory.Discrete.natTrans fun i ↦ f i.as)

end CategoryTheory.Limits.ColimitCocone.Discrete
