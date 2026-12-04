/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Family
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.EtaleNeighborhood

/-!
# Smooth covering families and the étale site

This module reexports the étale precoverage and topologies, along with the
smooth covering predicate and the construction that presents a scheme cover
as a family of arrows with a common target. Its smoothness imports also expose
étale neighborhoods, slicing by separable points, and closed points on smooth
schemes over fields.
-/

@[expose] public section

universe u v

namespace AlgebraicGeometry.Scheme.SmoothCovering

end AlgebraicGeometry.Scheme.SmoothCovering
