/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Regular
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Alteration
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents.Noetherian

/-!
# Regularity and alterations of algebraic spaces

This module re-exports regularity, tested on étale scheme atlases, and the theory of
alterations, which are proper dominant morphisms of integral spaces that are finite over
a nonempty open of the target. It also re-exports absolute normalization and the theory
of finite irreducible components on quasi-compact opens of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsAlteration

end AlgebraicGeometry.AlgebraicSpace.IsAlteration
