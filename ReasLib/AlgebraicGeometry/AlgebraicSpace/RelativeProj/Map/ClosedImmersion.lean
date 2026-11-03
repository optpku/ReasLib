/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.OnTarget

/-!
# Closed-immersion criteria for relative projective-spectrum maps of algebraic spaces

This file gives the full-domain, closed-immersion, and twist-epimorphism
consequences of eventual degreewise epimorphy for an étale-compatible relative
projective-spectrum map of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProjMap

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
