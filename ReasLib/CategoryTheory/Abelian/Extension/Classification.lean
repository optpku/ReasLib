/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Ext

@[expose] public section

/-!
# Classification of Fixed-Endpoint Extensions

@stack 010L
@stack 0AUL

This module transports the canonical additive structure on `Ext B A 1` to source-facing fixed-
endpoint extension classes.  It also packages pullback and pushout as additive maps between the
resulting extension groups.
-/

namespace CategoryTheory

universe w v u

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

namespace ExtensionClass

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A A' A'' B B' B'' : C}

end

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A A' B B' : C}

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A A' B B' : C}

section

variable [HasExt.{w} C]

end

section

variable [HasExt.{max u v} C]

namespace toExt

end toExt

end

end

end ExtensionClass

end CategoryTheory
