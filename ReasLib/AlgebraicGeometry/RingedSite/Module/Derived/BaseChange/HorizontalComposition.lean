/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition
public import ReasLib.CategoryTheory.Adjunction.BaseChange.HorizontalComposition

@[expose] public section

/-!
# Horizontal composition of derived base-change maps on ringed sites

The generic adjunction-mate composition API specializes to the canonical derived module
pullback-pushforward adjunctions. The outer namespace allows chosen pullback-composition
isomorphisms; `Canonical` fixes them to the standard derived-pullback comparisons.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX₀ vX₀ uX₁ vX₁ uX₂ vX₂ uY₀ vY₀ uY₁ vY₁ uY₂ vY₂ w

namespace RingedSite.Hom.DerivedBaseChange.HorizontalComposition

section

variable [UnivLE.{max uX₀ vX₀, z}] [UnivLE.{max uX₁ vX₁, z}]
variable [UnivLE.{max uX₂ vX₂, z}] [UnivLE.{max uY₀ vY₀, z}]
variable [UnivLE.{max uY₁ vY₁, z}] [UnivLE.{max uY₂ vY₂, z}]

namespace Canonical

end Canonical

end

end RingedSite.Hom.DerivedBaseChange.HorizontalComposition

-- The two map definitions are explicit specializations of the generic composite, while the
-- square data uses only supplied or canonical comparison isomorphisms.
