/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Isomorphism
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

@[expose] public section

/-!
# The Ext-One Class of a Fixed-Endpoint Extension

This module connects the endpoint-fixed quotient `ExtensionClass A B` with the canonical
degree-one derived-category object `Ext B A 1`.  Pullback and pushout are expressed as the
standard contravariant and covariant endpoint actions on `Ext`.
-/

namespace CategoryTheory

universe w v u

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A B : C}

namespace Extension

variable {S T : Extension A B}
variable {A' B' : C}

/-- The canonical degree-one `Ext` class of a fixed-endpoint short exact extension. -/
@[stacks 010L "Ext-one class of a fixed-endpoint extension"]
noncomputable abbrev extClass (S : Extension A B) : Ext B A 1 :=
  S.shortExact.extClass

end Extension

namespace ExtensionClass

variable {A' B' : C}

end ExtensionClass

end

end CategoryTheory
