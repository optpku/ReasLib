/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Homothety
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection.Finiteness

/-!
# Upper shriek and perfectness

This module re-exports the theory of coherent cohomology and homothety
maps for upper shriek. It also exposes local Tor dimension for complexes
on ringed spaces and finiteness properties of local complete intersection
morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Compactification
namespace Of
namespace UpperShriek

end UpperShriek
end Of
end Compactification
end Scheme
end AlgebraicGeometry
