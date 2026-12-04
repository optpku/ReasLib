/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FiniteOrder

/-!
# Pseudo-coherence and finite-order thickenings of algebraic spaces

This module re-exports pseudo-coherence of derived modules, expressed by local
strictly perfect approximations on the small étale site, and derived pullback
along morphisms of algebraic spaces. It also re-exports finite-order thickenings,
the closed immersions whose defining ideal sheaves are nilpotent.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsFiniteOrderThickening

end AlgebraicGeometry.AlgebraicSpace.IsFiniteOrderThickening
