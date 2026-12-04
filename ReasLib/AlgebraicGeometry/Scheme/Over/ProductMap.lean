/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Imports for maps between fiber products of schemes

This module re-exports Mathlib's finite limits of schemes, including the
pullbacks that give products over a fixed base scheme. It also re-exports
lemmas for pullback and pushout squares, including pasting lemmas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
