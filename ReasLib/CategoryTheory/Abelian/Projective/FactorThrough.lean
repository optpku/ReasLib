/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Projective.Ext
public import ReasLib.CategoryTheory.ObjectProperty.FactorThrough

@[expose] public section

/-!
# Projective factorisation detected by `Ext¹`

In an abelian category with enough projectives, a morphism factors through a projective object
exactly when precomposition by that morphism kills every degree-one extension.  This is the
generic obstruction theorem behind ideal-projectivity criteria for modules.
@stack 0G92
-/

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

universe w v u

namespace CategoryTheory.Projective

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

end CategoryTheory.Projective
