/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.SingularPointSequence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.RingTheory.Normal.RationalSingularity

/-!
# Blowups and duality for rational singularities

This module gathers the scheme-theoretic imports for studying resolutions by
blowing up closures of singular points. It re-exports blowups, point closures,
and the regular locus, together with dualizing complexes, dualizing and
invertible modules on schemes, and the normal local ring setting.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace IsRationalSingularity

end IsRationalSingularity
