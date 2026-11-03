/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Generator.SubobjectExtension.Lifting
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Injectivity Tested on Subobjects of a Generator

In a Grothendieck abelian category, extension from subobjects of one separator detects injective
objects.  The intermediate lifting-property statement is exposed separately for downstream use.
-/

open CategoryTheory Limits ZeroObject
open CategoryTheory.IsGrothendieckAbelian
open CategoryTheory.MorphismProperty

universe w v u

namespace CategoryTheory.Generator.HasSubobjectExtension

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
variable {U I : C}

end CategoryTheory.Generator.HasSubobjectExtension
