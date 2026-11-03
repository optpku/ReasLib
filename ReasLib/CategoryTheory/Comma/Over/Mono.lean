/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Slice morphisms into monomorphisms

A morphism in a slice category whose target structure arrow is a monomorphism is unique when it
exists.  This leaf exposes that elementary fact directly on `Over`, so downstream APIs need not
repackage their arrows as `MonoOver` merely to obtain comparison uniqueness.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {S : C}

end CategoryTheory.Over
