/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective amplitude from derived extension groups

@stack 0A5T

The forward vanishing statement only uses a bounded injective representative.  Reconstructing
such a representative from one boundary group uses enough injectives, while detecting both
t-structure bounds from all heart objects also uses enough projectives.
-/

@[expose] public section

open CategoryTheory
open scoped DerivedExt

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

namespace InjectiveAmplitude

variable [EnoughInjectives C]

end InjectiveAmplitude

end CategoryTheory.DerivedCategory
