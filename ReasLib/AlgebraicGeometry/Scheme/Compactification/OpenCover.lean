/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.ProperExtension

/-!
# Compactifications and Noetherian schemes

This module re-exports Mathlib's Noetherian scheme theory and the
`Compactification.ProperExtension` interface, which brings together
compactifications with a fixed interior, blowups, and finite-type morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of

end AlgebraicGeometry.Scheme.Compactification.Of
