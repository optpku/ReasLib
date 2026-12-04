/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import Mathlib.Topology.JacobsonSpace

/-!
# Closed subschemes of projective space

This module re-exports the construction of projective hypersurfaces as the
projective spectra of quotients by homogeneous principal ideals. It also exposes
the canonical reduced closed subscheme on a closed subset, the radical ideal
criterion for reducedness, and the topology of Jacobson spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace

universe u

namespace AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme

end AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
