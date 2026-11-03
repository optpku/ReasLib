/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.SiteExtComparison
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Linear.FunctorCategory

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace ActualLinearSheafHom
variable (Y : Scheme.{u}) (R : Type (u + 1)) [CommRing R]
variable (F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]

end ActualLinearSheafHom
