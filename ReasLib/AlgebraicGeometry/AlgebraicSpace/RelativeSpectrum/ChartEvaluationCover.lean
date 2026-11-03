/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.ChartEvaluation
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Extend relative-spectrum point evaluation across affine chart covers

The source chart may be nonaffine. Pull its native affine-open covering back
to the test scheme, evaluate each actual affine chart by scalar extension,
then use the test scheme's structure sheaf to amalgamate the ring maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {E : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
