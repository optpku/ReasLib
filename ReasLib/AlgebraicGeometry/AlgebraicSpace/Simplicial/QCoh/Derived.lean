/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Homology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.QCoh.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Module.EtaleDerived

/-! # Unbounded derived categories with quasi-coherent homology -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

namespace QCohDerived

end QCohDerived

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
