/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.ProperFlat

/-!
# Upper shriek and dualizing complexes

This module re-exports the compactification construction of upper shriek
and its flat-morphism theory. It also exposes locality for dualizing
complexes and the theory of relative dualizing complexes for proper flat
morphisms.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.StructuredArrow
open DerivedCategory.Plus.CohomologyIn
open RingedSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Scheme.Compactification
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat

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
