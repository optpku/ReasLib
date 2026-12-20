/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra

/-!
# Differential graded module sheaves

This leaf owns right modules over a differential graded algebra sheaf on an arbitrary ringed site,
together with their category and the forgetful functor to cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

-- Local declaration justification (parser conflict): this lexical alias avoids introducing a
-- public `Mod(𝒪)` notation overlapping the established differential-graded `Mod(...)` scope; it
-- carries no local choice or instance.
local notation "ModO" => ringedSiteModuleCategory J 𝒪
-- Local declaration justification (parser conflict): this complex alias is tied to the preceding
-- ambient-module parser boundary and carries no local choice or instance.
local notation "CpxO" => CochainComplex ModO ℤ

namespace DifferentialGradedModule

/-- Scoped notation for differential graded right module sheaves. -/
scoped[SheafOfModules.RingedSite.DifferentialGradedModule] notation:max
    "Mod(" 𝒜:arg ", " "d" ")" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedModule 𝒜

end DifferentialGradedModule

open scoped SheafOfModules.RingedSite.DifferentialGradedModule

namespace DifferentialGradedModule

namespace Hom

end Hom

end DifferentialGradedModule

end

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

namespace DifferentialGradedModule

end DifferentialGradedModule

end

end SheafOfModules.RingedSite
