/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Covering
public import ReasLib.AlgebraicGeometry.GroupoidsOver.CoveringLift

/-!
# Covering by essential image from geometric covering lifts

A 1-morphism that admits a `τ`-covering lift of every object covers by
essential image on the associated `τ`-site. Smooth surjective morphisms
do so étale-locally; surjective flat morphisms locally of finite presentation
do so fppf-locally.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
