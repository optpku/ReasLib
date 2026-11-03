/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Map
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.Restriction

noncomputable section

universe u v

namespace SheafOfModules.RingedSite
namespace FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

section IdealModule

variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} {π : 𝒪' ⟶ 𝒪}
variable [Sheaf.IsLocallySurjective π]

namespace ModuleExtension

variable {hπ : KernelIdeal.IsSquareZero π}
variable {F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪}

/- Assemble a prescribed extension from its middle module, endpoint maps, and defining certificates. -/

/- The canonical infinitesimal map of an extension recovers the prescribed c. -/

/- An extension is a short exact mixed-scalar sequence whose infinitesimal action
recovers the prescribed c. -/

end ModuleExtension

end IdealModule

section IdealMap

variable {𝒪 𝒪1 𝒪2 : Sheaf J CommRingCat.{max u v}}
variable {π1 : 𝒪1 ⟶ 𝒪} {π2 : 𝒪2 ⟶ 𝒪}
variable [Sheaf.IsLocallySurjective π1] [Sheaf.IsLocallySurjective π2]

/- The induced kernel map is compatible with the inclusions of ℐᵢ into 𝒪'ᵢ. -/

end IdealMap

end FirstOrderThickening
end SheafOfModules.RingedSite
