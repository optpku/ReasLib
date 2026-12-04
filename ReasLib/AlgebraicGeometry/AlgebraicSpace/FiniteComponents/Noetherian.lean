/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian

/-!
# Finite irreducible components and Noetherian algebraic spaces

This module re-exports the theory of finite irreducible components on quasi-compact opens
of algebraic spaces and the theory of locally Noetherian algebraic spaces. The two
properties are formulated using étale scheme atlases: the source has finitely many
irreducible components on each quasi-compact open for the first property, and is locally
Noetherian for the second.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.HasFiniteIrreducibleComponentsOnCompactOpens

end AlgebraicGeometry.AlgebraicSpace.HasFiniteIrreducibleComponentsOnCompactOpens
