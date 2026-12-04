/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedImmersion.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Immersion

/-!
# Curve duality and closed immersions

This module brings together the curve duality imports and the theory of
immersions of schemes. It also re-exports the scheme version of the derived
internal Hom comparison for a closed immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open RingedSpace.Hom
open RingedSpace.Hom.ModulePushforward.ClosedImmersion
open RingedSpace.ModuleDerived.ClosedImmersion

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
