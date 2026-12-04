/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.FiniteSeparable
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.FiniteSeparable

/-!
# Geometric connectedness and étale neighborhoods

This module reexports the scheme API for geometric connectedness over a field
and the API for residue fields of étale neighborhoods, including the ring-level
results on finite separable residue field extensions at étale points.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GeometricallyConnected

end AlgebraicGeometry.GeometricallyConnected
