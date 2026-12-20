/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms from Explicit Invertibility Certificates

This file provides a data-level bridge from an explicit `IsIso f` certificate to the
corresponding isomorphism. It avoids installing proof-local instances merely to use `asIso`.
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.IsIso

variable {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y}

/-- Reinterpret a morphism equipped with an explicit invertibility certificate as an
isomorphism. -/
noncomputable def toIso (hf : IsIso f) : X ≅ Y :=
  @asIso C _ X Y f hf

end CategoryTheory.IsIso
