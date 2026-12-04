/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineStratification
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover

/-!
# Affine stratifications and affine open covers

This module re-exports affine stratifications, whose reduced strata and
their immersions into the ambient scheme are affine. It also re-exports
the affine-cover number, the least size of a finite affine open cover for
a quasi-compact scheme.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.AffineOpenCover

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.AffineOpenCover

namespace AlgebraicGeometry.Scheme.FiniteAffineStratification

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.FiniteAffineStratification
