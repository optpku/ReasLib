/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Duality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.InternalHom

/-!
# Upper shriek and dualizing complexes

This module gathers the upper-shriek projection-formula imports and the interfaces for
duality with a dualizing complex on a locally Noetherian scheme. It also re-exports
the comparison of derived pullback with internal Hom on ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Over CategoryTheory.StructuredArrow
open DerivedCategory.Plus.CohomologyIn
open RingedSite.Hom.DerivedAdjunction RingedSpace.ModuleDerived.KFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
