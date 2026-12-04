/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Fiber.GeometricallyReduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Geometrically reduced fibres and proper morphisms of algebraic spaces

This module re-exports the framework for testing geometric reducedness of
fibres over field-valued points, together with the algebraic-space modules on
properness, flatness, and finite presentation. Flatness is tested on étale
scheme squares, and finite presentation combines local finite presentation
with quasi-compactness and quasi-separatedness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
