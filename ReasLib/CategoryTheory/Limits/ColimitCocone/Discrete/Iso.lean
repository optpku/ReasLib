/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Limits.ColimitCocone.Discrete.Morphism
public import ReasLib.CategoryTheory.Limits.ColimitCocone.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms between Explicit Colimits of Discrete Families

This leaf turns a family of component isomorphisms into the induced isomorphism between any
explicit colimits of the corresponding discrete diagrams. It is the coproduct-facing adapter to
the shape-independent `ColimitCocone.mapIso` API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u u'

namespace CategoryTheory.Limits.ColimitCocone.Discrete

variable {I : Type u}
variable {C : Type u'} [Category.{v} C]

/-- The isomorphism between explicit colimits of two discrete families induced componentwise. -/
@[stacks 002F "explicit coproduct cocone isomorphism"]
def mapIso {F G : I → C}
    (P : ColimitCocone (CategoryTheory.Discrete.functor F))
    (Q : ColimitCocone (CategoryTheory.Discrete.functor G))
    (e : ∀ i : I, F i ≅ G i) : P.cocone.pt ≅ Q.cocone.pt :=
  ColimitCocone.mapIso P Q (CategoryTheory.Discrete.natIso fun i ↦ e i.as)

end CategoryTheory.Limits.ColimitCocone.Discrete
