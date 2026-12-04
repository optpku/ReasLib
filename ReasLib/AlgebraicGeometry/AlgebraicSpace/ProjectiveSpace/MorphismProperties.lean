/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation

/-!
# Projective space and finite presentation for algebraic spaces

This module re-exports the construction of projective `n`-space over a scheme `S` as
an algebraic space over `S`. It also re-exports the finite presentation condition
for morphisms of algebraic spaces, which combines local finite presentation,
quasi-compactness, and quasi-separatedness.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace

end AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace
