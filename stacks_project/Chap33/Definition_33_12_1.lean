/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular
import StacksCheckRecall

@[expose] public section

/-!
# Definition 33.12.1 compatibility entry point

The field-extension stalkwise API for geometrically regular locally Noetherian
schemes is owned by
`ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular`.
-/

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Definition 33.12.1 (1): a locally Noetherian scheme over a field is geometrically regular
at a point when every point above it after every essentially finite-type field extension has
a regular local ring. -/

/- Definition 33.12.1 (2): a locally Noetherian scheme over a field is geometrically regular
when it is geometrically regular at every point. -/

