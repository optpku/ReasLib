/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Composition of base-change maps of topoi

The Beck-Chevalley map of a square of left-exact adjunctions is compatible
with both vertical and horizontal pasting.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.TwoSquare
open scoped MorphismOfTopoiIn TwoSquare

noncomputable section

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈
universe v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ w

namespace CategoryTheory.MorphismOfTopoiIn

variable {B' : Type u₁} [Category.{v₁} B']
variable {B : Type u₂} [Category.{v₂} B]
variable {C'' : Type u₃} [Category.{v₃} C'']
variable {C' : Type u₄} [Category.{v₄} C']
variable {C : Type u₅} [Category.{v₅} C]
variable {D'' : Type u₆} [Category.{v₆} D'']
variable {D' : Type u₇} [Category.{v₇} D']
variable {D : Type u₈} [Category.{v₈} D]
variable {JB' : GrothendieckTopology B'} {JB : GrothendieckTopology B}
variable {JC'' : GrothendieckTopology C''} {JC' : GrothendieckTopology C'}
variable {JC : GrothendieckTopology C}
variable {JD'' : GrothendieckTopology D''} {JD' : GrothendieckTopology D'}
variable {JD : GrothendieckTopology D}

/-- The Beck-Chevalley transformation obtained by taking the mate of a square
of inverse-image functors. -/
noncomputable def baseChange
    (k : MorphismOfTopoiIn JB JB')
    (f' : MorphismOfTopoiIn JC' JB')
    (f : MorphismOfTopoiIn JC JB)
    (l : MorphismOfTopoiIn JC JC')
    (square : TwoSquare (l⁻¹) (f⁻¹) (f'⁻¹) (k⁻¹)) :
    f.pushforward ⋙ l⁻¹ ⟶ k⁻¹ ⋙ f'.pushforward :=
  (mateEquiv f.adjunction f'.adjunction square)

end CategoryTheory.MorphismOfTopoiIn
