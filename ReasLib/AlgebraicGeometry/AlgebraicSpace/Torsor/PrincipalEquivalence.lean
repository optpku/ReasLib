/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Fppf torsors and principal homogeneous spaces

This module collects the stack comparison that views an fppf torsor under a
group algebraic space as a principal homogeneous space. It also re-exports
flatness and local finite presentation for morphisms of algebraic spaces,
both tested on étale scheme squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupAlgebraicSpace

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Classifying

end AlgebraicGeometry.GroupAlgebraicSpace.Classifying
