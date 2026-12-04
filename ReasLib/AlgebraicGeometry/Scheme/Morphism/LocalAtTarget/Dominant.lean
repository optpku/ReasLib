/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.OpenBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Dominance and open base change

This module reexports the theorem that a morphism with dense image remains dominant
after base change along a morphism whose underlying map is open. It also reexports
the fpqc site of schemes.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsDominant

end AlgebraicGeometry.IsDominant
