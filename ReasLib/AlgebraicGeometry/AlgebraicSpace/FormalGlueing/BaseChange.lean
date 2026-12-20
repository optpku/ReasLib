/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage

/-! # Base change of closed complements and formal-glueing squares -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormalGlueing

/-- The chosen fibre product `Z' = Z ×_X X'`, isomorphic to the symmetric fibre product
`X' ×_X Z` by `pullbackSymmetry`. -/
abbrev Z' {S : Scheme.{u}} {X Z X' : AlgebraicSpace S} (i : Z ⟶ X) (g : X' ⟶ X) :
    AlgebraicSpace S :=
  Limits.pullback i g

/-- The chosen fibre product `Y' = Y ×_X X'`, isomorphic to the symmetric fibre product
`X' ×_X Y` by `pullbackSymmetry`. -/
abbrev Y' {S : Scheme.{u}} {X Y X' : AlgebraicSpace S} (f : Y ⟶ X) (g : X' ⟶ X) :
    AlgebraicSpace S :=
  Limits.pullback f g

/-- The base change `i' : Z' ⟶ X'` of a closed immersion `i : Z ⟶ X`. -/
abbrev i' {S : Scheme.{u}} {X Z X' : AlgebraicSpace S} (i : Z ⟶ X) (g : X' ⟶ X) :
    Z' i g ⟶ X' :=
  Limits.pullback.snd i g

/-- The base change `f' : Y' ⟶ X'` of `f : Y ⟶ X`. -/
abbrev f' {S : Scheme.{u}} {X Y X' : AlgebraicSpace S} (f : Y ⟶ X) (g : X' ⟶ X) :
    Y' f g ⟶ X' :=
  Limits.pullback.snd f g

/-- The projection `Z' ⟶ Z` of the chosen fibre product. -/
abbrev toZ {S : Scheme.{u}} {X Z X' : AlgebraicSpace S} (i : Z ⟶ X) (g : X' ⟶ X) :
    Z' i g ⟶ Z :=
  Limits.pullback.fst i g

/-- The projection `Y' ⟶ Y` of the chosen fibre product. -/
abbrev toY {S : Scheme.{u}} {X Y X' : AlgebraicSpace S} (f : Y ⟶ X) (g : X' ⟶ X) :
    Y' f g ⟶ Y :=
  Limits.pullback.fst f g

end AlgebraicGeometry.AlgebraicSpace.FormalGlueing

open AlgebraicGeometry.AlgebraicSpace.FormalGlueing

namespace AlgebraicGeometry.AlgebraicSpace.Modules.FormalGlueing

end AlgebraicGeometry.AlgebraicSpace.Modules.FormalGlueing
