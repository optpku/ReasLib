/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Triple

/-! # Integer-graded twist families and algebra comparisons -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

namespace TwistFamily

variable {S : Scheme.{u}} {P : AlgebraicSpace S}

end TwistFamily

namespace GradedAlgebraComparison

variable {S : Scheme.{u}} {Y Y' : AlgebraicSpace S} {f : Y' ⟶ Y}

end GradedAlgebraComparison

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
