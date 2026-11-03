/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationBaseChange

/-!
# Connections on a commutative ringed site

A connection is linear over the coefficient sheaf and satisfies the Leibniz rule over
the structure sheaf. Its values lie in the sheaf tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {A O : Sheaf J CommRingCat.{max u v}}

namespace Connection

variable {φ : A ⟶ O} {Ω F : ringedSiteModuleCategory J O}
variable {D : SheafOfModules.RelativeDerivation φ Ω}

end Connection

namespace ExteriorCalculus

variable {φ : A ⟶ O} {Ω : ringedSiteModuleCategory J O}
variable {D : SheafOfModules.RelativeDerivation φ Ω}

end ExteriorCalculus

namespace Connection

variable {φ : A ⟶ O} {Ω F : ringedSiteModuleCategory J O}
variable {D : SheafOfModules.RelativeDerivation φ Ω}

-- Visibility justification: the exposed construction uses private tensor-descent operations
-- whose names remain implementation details rather than public mathematical declarations.

end Connection

end SheafOfModules.RingedSite
