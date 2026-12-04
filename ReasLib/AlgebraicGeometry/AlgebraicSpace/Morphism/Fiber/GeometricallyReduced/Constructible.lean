/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Constructible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Fiber.GeometricallyReduced
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructibility and geometrically reduced fibres of algebraic spaces

This module re-exports étale-local constructibility of subsets of points and the
geometrically reduced fibre locus, which is tested on field-valued representatives
of points. It also re-exports quasi-compactness for algebraic spaces and their
morphisms, and local finite presentation tested on étale scheme squares.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
