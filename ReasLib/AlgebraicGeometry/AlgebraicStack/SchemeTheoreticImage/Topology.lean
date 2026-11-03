/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Closure
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact

/-!
# Topology of scheme-theoretic images of algebraic stacks

The underlying point set of a scheme-theoretic image of a quasi-compact
morphism is the closure of the image on points in the canonical topology.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsSchemeTheoreticImage

end AlgebraicGeometry.AlgebraicStack.IsSchemeTheoreticImage
