/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of simplicial copowers in the object variable

A fixed simplicial set acts on simplicial objects by copower. This file owns the induced
components, morphisms, and endofunctor in the simplicial-object variable.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

section ObjectVariable

variable (U : SSet.{w})
variable {W W' : SimplicialObject C}

/-- The raw component of the copower morphism induced by a morphism in the
simplicial-object variable. -/
@[stacks 017E "copower induced component"]
abbrev copower.homApp
    [HasCopower U W] [HasCopower U W']
    (f : W ⟶ W') (Δ : SimplexCategoryᵒᵖ) :
    (copower U W).obj Δ ⟶ (copower U W').obj Δ :=
  Functor.indexedCoprod.homApp U f Δ

/-- The morphism of simplicial copowers induced by a morphism `f : W ⟶ W'` in the
simplicial-object variable. Degreewise, it maps each summand by `f.app Δ`. -/
@[stacks 017E "copower morphism in the object variable"]
abbrev copower.hom
    [HasCopower U W] [HasCopower U W']
    (f : W ⟶ W') :
    copower U W ⟶ copower U W' :=
  Functor.indexedCoprod.hom U f

end ObjectVariable

section ObjectVariableFunctor

variable (U : SSet.{w})
variable [HasCopowers U C]

/-- The functor `X ↦ copower U X` in the simplicial-object variable. -/
@[stacks 017E "copower functor in the object variable"]
abbrev copower.functor : SimplicialObject C ⥤ SimplicialObject C :=
  Functor.indexedCoprod.functor U

end ObjectVariableFunctor

end CategoryTheory.SimplicialObject
