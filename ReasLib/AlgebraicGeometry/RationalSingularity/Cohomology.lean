/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.DimensionOne
public import ReasLib.RingTheory.Normal.RationalSingularity

/-!
# Cohomological tools for rational singularities

This module brings together the cohomology of scheme modules and the theory of
higher direct images of quasi-coherent modules for proper morphisms with
fibers of dimension at most one. It also re-exports modifications of schemes
and the normal local ring theory used in studying rational singularities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace IsRationalSingularity

end IsRationalSingularity
