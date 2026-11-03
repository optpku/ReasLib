/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.SmoothH0
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.Genus
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Curve
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over.Proper

/-!
# Genus loci of smooth curve families

Smooth curve families with universally trivial structure-sheaf pushforward
and one-dimensional fibres decompose into clopen loci of fixed genus.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
