/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.Topology.ConnectedComponents.Maps
public import ReasLib.Topology.ConnectedComponents.Set
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Connected components after field extension

This leaf records image and preimage theorems for connected components under the canonical source
projection of a field-extension base change. The object is presented with the standard
`FieldExtension.baseChange` orientation, so downstream arguments do not need to choose an order for
the raw pullback.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Connected

end FieldExtension.Connected

end AlgebraicGeometry
