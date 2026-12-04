/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeFiltration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Hodge filtration and line bundles for Chern classes

This module collects the imports for Chern classes of line bundles in de Rham cohomology.
It re-exports the Picard group and invertible modules on schemes, together with the
degree truncations and derived global sections used for the Hodge filtration.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex ComplexShape
  CochainComplex.Brutal.Stage CategoryTheory.Functor.RightDerived.Homotopy

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

namespace ChernClassContext

end ChernClassContext

end AlgebraicGeometry.Scheme.DeRham
