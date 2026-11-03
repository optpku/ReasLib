/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Quadruple
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback

/-! # The actual geometric pullback of a fixed-degree quadruple -/

@[expose] public section
open CategoryTheory AlgebraicGeometry
open SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.RelativeProjDegreeQuadruple

variable {S : Scheme.{u}} {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf} {d : ℕ}

end AlgebraicGeometry.RelativeProjDegreeQuadruple
