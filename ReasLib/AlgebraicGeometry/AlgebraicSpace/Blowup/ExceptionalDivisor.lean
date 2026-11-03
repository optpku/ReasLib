/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.AssociatedSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Sections

/-!
# Exceptional divisors of Rees blowups

For a blowup presentation `π`, write `E = exceptionalDivisor π` and
`L(n) = π.reesTwist.twistModule n`. The canonical comparison `L(-1) ≅ 𝒪(E)`
is normalized by the degree-one Rees map and the multiplication of twists.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Blowup

variable {S : Scheme.{u}} {X : AlgebraicSpace S} 

-- The predicate exposes the evaluation equation without making its one-use map public.

end AlgebraicGeometry.AlgebraicSpace.Blowup
