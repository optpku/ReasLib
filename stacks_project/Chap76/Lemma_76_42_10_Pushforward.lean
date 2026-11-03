/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Proper

/-!
# Coherent pushforward along proper morphisms of algebraic spaces

Ordinary pushforward of a coherent module along a proper morphism to a
locally Noetherian algebraic space remains coherent, and is recorded as an
object of `Coh`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

