/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Comparison

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.Scheme.Hom
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Kunneth

variable {S X Y : Scheme.{u}}
variable (a : X ⟶ S) (b : Y ⟶ S)

/- This bridge exposes the reusable total-complex comparison API. -/

end AlgebraicGeometry.Scheme.DeRham.Kunneth
