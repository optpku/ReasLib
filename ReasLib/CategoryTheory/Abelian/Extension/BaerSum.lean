/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Extension.PullPush

@[expose] public section

/-!
# Baer Sums of Fixed-Endpoint Extensions

This module constructs the split extension, negation, biproduct extension, and Baer sum before
passing to endpoint-preserving isomorphism classes.  It deliberately keeps the source-facing
quotient operations separate from the canonical additive structure on `Ext B A 1`.
-/

namespace CategoryTheory

universe v u

open Limits

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : C}

namespace Extension

variable {S T : Extension A B}

end Extension

namespace ExtensionClass

variable {A' B' : C}

end ExtensionClass

end

end CategoryTheory
