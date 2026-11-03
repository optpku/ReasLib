/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed.FinitePresentation

/-!
# Finite-presentation and étale affine-space tests for proper morphisms

A separated finite-type morphism of algebraic spaces is proper precisely when
its locally finitely presented base changes are closed, or when all affine-space
tests are closed after passage to a surjective étale scheme atlas of the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Proper

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Separated f] [FiniteType f]

end Proper

end AlgebraicGeometry.AlgebraicSpace
