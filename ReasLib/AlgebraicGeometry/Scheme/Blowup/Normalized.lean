/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization

/-!
# Imports for normalized blowups

This module re-exports the scheme blowup interface, reduced closures of points,
and absolute normalization via the spectra of the residue fields at generic
points. These ingredients give the center, blowup, and normalization used in
the normalized blowup of a point closure.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace NormalizedBlowup

end NormalizedBlowup

end AlgebraicGeometry.Scheme
