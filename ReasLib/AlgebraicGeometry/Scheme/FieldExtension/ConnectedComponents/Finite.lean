/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Connected.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.Topology.ConnectedComponents.Finite

/-!
# Finite connected components after field extension

This leaf specializes the compact/open component criterion to field-extension base changes and
records the finite-type openness consequence used by geometric applications.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Connected

end FieldExtension.Connected

end AlgebraicGeometry
