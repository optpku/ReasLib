/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The ideal sheaf of the zero scheme of a section of a constant-rank finite locally free
module, defined by the preceding Fitting ideal of the section cokernel. -/
noncomputable def sectionZeroIdeal (E : X.Modules) (r : ℕ)
    [E.IsFiniteLocallyFreeOfRank r] (s : E.sections) : X.IdealSheafData :=
  Scheme.precedingFittingIdealSheaf (cokernel (E.unitHomEquiv.symm s)) r

end AlgebraicGeometry.Scheme.Modules
