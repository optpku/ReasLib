/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.PullbackAlgebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Map.Partial

/-!
# Étale restriction of relative projective-spectrum maps of algebraic spaces

A relative projective-spectrum map over an algebraic space restricts along a
scheme morphism `g : W ⟶ X` to an open of `Q ×_X W`, a morphism to `P ×_X W`,
and degreewise twist comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.RelativeProj
open SheafOfModules.RingedSite
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProjMap

variable {S : Scheme.{u}} {X P Q : AlgebraicSpace S}
variable {πP : P ⟶ X} {πQ : Q ⟶ X}

end AlgebraicGeometry.AlgebraicSpace.RelativeProjMap
