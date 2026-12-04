/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.DualizingModule

/-!
# Equidimensionality and normalized dualizing complexes

This module re-exports equidimensionality, expressed by equality of the Krull
dimensions of irreducible components, and relative normalization of dualizing
complexes along finite-type morphisms. It also exposes dualizing modules on ringed
spaces and the affine comparison between the sheaf associated to a derived Hom and
the derived internal Hom of the associated sheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplex
namespace RelativeTo

end RelativeTo
end NormalizedDualizingComplex
end Hom
end Scheme
end AlgebraicGeometry
