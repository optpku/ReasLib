/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme.CoordinateIdeal
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Imports for irreducibility of projective closed subschemes

This module re-exports the coordinate ideal reconstructed from the affine
charts of a projective closed subscheme and the ideal-sheaf construction of
closed subschemes. It also exposes the theory of embedded associated points
and the definition of a curve as a variety of Krull dimension one.
-/

@[expose] public section

open CategoryTheory Set TopologicalSpace

universe u

namespace AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme

end AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
