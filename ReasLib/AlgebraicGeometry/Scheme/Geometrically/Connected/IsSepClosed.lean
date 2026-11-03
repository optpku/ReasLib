/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.GeometricallyIrreducible
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.ConnectedComponents

/-!
# Geometric connectedness over separably closed fields

This module relates connectedness and geometric connectedness over separably closed fields and
describes connected components after arbitrary field extension.
-/

@[expose] public section

open CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Connected

end FieldExtension.Connected

namespace GeometricallyConnected

end GeometricallyConnected

end AlgebraicGeometry
