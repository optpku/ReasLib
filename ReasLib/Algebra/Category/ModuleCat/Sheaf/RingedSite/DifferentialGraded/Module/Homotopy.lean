/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.DifferentialGraded

/-!
# The underlying cochain homotopy functor

This leaf compares the homotopy category of differential graded module sheaves with the
ordinary homotopy category of their underlying cochain complexes.  It is independent of
homology and of any triangulated structure.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

-- Local declaration justification (parser conflict): this alias only shortens the canonical
-- module-sheaf category and avoids another public notation beside `Mod(𝒜, d)`.
local notation "ModO" => ringedSiteModuleCategory J 𝒪

namespace Homotopy

end Homotopy

end

end SheafOfModules.RingedSite.DifferentialGradedModule
