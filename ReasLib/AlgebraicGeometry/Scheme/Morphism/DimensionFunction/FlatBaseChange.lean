/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic

/-!
# δ-dimension and flat compatibility

This module reexports δ-dimension for irreducible closed subsets and closed
subschemes, together with compatibility of dimension functions along flat
morphisms. Compatibility requires a fixed integer shift at the generic points
of each fibre. The module also reexports the soberification topology on
irreducible closed subsets.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

end Hom
end Scheme
end AlgebraicGeometry
