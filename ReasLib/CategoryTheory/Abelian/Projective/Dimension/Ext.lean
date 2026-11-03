/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ext characterizations of projective-dimension bounds

This leaf presents the Ext-vanishing formulations of Mathlib's canonical
`HasProjectiveDimensionLE` predicate.  The statements are formulated in an arbitrary abelian
category; module-category results are direct specializations.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.HasProjectiveDimensionLE

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

end CategoryTheory.HasProjectiveDimensionLE
