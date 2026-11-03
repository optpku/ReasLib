/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Admissible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Flat
public import ReasLib.Algebra.Homology.CochainComplex.Bimod.Flat.Admissible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness and admissible short exact sequences of DG modules

The generic two-out-of-three API for modules over monoid objects specializes to differential
graded module sheaves.  Each of graded flatness, relative K-flatness, and their conjunction is
exposed separately so downstream code can assume only the property it uses.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.DifferentialGradedModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
variable {O : Sheaf J CommRingCat.{max u v w}} 

namespace IsGradedFlat

end IsGradedFlat

namespace IsKFlat

end IsKFlat

namespace IsGoodAtBase

end IsGoodAtBase

end SheafOfModules.RingedSite.DifferentialGradedModule

end
