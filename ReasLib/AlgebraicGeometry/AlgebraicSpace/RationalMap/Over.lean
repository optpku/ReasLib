/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiSite.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Basic

/-!
# Morphisms over a base for rational maps of algebraic spaces

A partial map of algebraic spaces is a morphism over `B` when its underlying
morphism commutes with the structure morphisms to `B`. A rational map is a
`B`-rational map when some representative partial map is a morphism over `B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace PartialMap

/-- A partial map is a morphism over `B` when its underlying morphism is a morphism over `B`. -/
abbrev IsOver (B : AlgebraicSpace S) [OverClass X B] [OverClass Y B] (f : PartialMap X Y) : Prop :=
  HomIsOver f.hom B

/-- A partial map is over `B` if and only if the triangle with the structure morphisms of `X`
and `Y` over `B` commutes. -/
theorem isOver_iff {B : AlgebraicSpace S} [OverClass X B] [OverClass Y B] {f : PartialMap X Y} :
    f.IsOver B ↔ f.hom ≫ Y ↘ B = f.domain.hom ≫ X ↘ B :=
  ⟨fun h ↦ h.comp_over, fun h ↦ ⟨h⟩⟩

end PartialMap

end AlgebraicGeometry.AlgebraicSpace

