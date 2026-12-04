/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Quasicoherent

/-!
# Upper shriek and coherent cohomology

This module re-exports the compactification and derived functor interfaces used for
upper shriek. It also exposes the inclusion of bounded-below derived objects with
coherent cohomology into those with quasicoherent cohomology on a locally Noetherian
scheme.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.StructuredArrow
open DerivedCategory.Plus
open DerivedCategory.Plus.CohomologyIn
open RingedSpace
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Compactification
namespace Of

end Of
end Compactification
end Scheme
end AlgebraicGeometry
