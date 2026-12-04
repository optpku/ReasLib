/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Properties
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.CohenMacaulay.Module

/-!
# Dualizing complexes and local algebra for curves

This module collects the proper duality imports used for curves over a field, together
with the field-algebra structures on stalks and residue fields. It also reexports
Cohen–Macaulay conditions for modules, which compare depth with the dimension of the
support over a Noetherian local ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open DerivedCategory.ShiftedHom.Boundary
open scoped DerivedExt ENat

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry
