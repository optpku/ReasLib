/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Constructible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Constructibility and morphisms of algebraic spaces

This module reexports étale-local constructibility of subsets of algebraic-space
points, quasi-compactness of algebraic spaces and their morphisms, and the
locally of finite presentation property for morphisms. Constructibility is
tested by inverse image along étale maps from schemes, and quasi-compactness
of a morphism is tested on pullbacks to quasi-compact algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
