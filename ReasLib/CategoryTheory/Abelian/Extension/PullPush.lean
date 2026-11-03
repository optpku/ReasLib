/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.Isomorphism

@[expose] public section

/-!
# Pullbacks and Pushouts of Fixed-Endpoint Extensions

This module gives concrete base-change constructions for short exact sequences with fixed
endpoints.  The constructions retain their chosen pullback and pushout middle objects, while the
quotient-level API records their invariant extension classes.
-/

namespace CategoryTheory

universe v u

open Limits

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C}

namespace Extension

variable {S T : Extension A B}
variable {A' B' : C}

end Extension

namespace ExtensionClass

variable {A' A'' B' B'' : C}

end ExtensionClass

end

end CategoryTheory
