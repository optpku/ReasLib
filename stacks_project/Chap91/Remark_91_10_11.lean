/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ModuleExtension.Connecting
import StacksCheckRecall

/-!
# Connecting map of a kernel SES versus the existence obstruction

Along a complex of first-order thickenings of a ringed topos, an 08MB extension on the
middle thickening pushes out to the first thickening. Its Ext¹ class, formed using the
canonical trivialization, is sent by the connecting map of a kernel short exact sequence
to the existence obstruction on the last thickening.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian (Ext)
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.FirstOrderThickening

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace ModuleExtension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {𝒪 𝒪1 𝒪2 𝒪3 : Sheaf J CommRingCat.{max u v}}
variable [HasExt.{w} (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]
variable [HasFunctorialInjectives (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]

/- Remark 91.10.11: Let (Sh(C), 𝒪) be a ringed topos and ℱ an 𝒪-module. After
identifying the underlying topoi, the thickening maps are ring-sheaf maps
πᵢ : 𝒪'ᵢ ⟶ 𝒪. A complex of first-order thickenings is packaged as morphisms
f : Hom π1 π2 and g : Hom π2 π3 with IsComplex f g. Let (𝒦ᵢ, cᵢ) be 𝒪-modules
and maps cᵢ : ℐᵢ ⊗ ℱ ⟶ 𝒦ᵢ, and let 0 ⟶ 𝒦₃ ⟶ 𝒦₂ ⟶ 𝒦₁ ⟶ 0 be a short exact
sequence of 𝒪-modules making the two infinitesimal-map squares commute. Given
an 08MB extension ℱ'₂ of ℱ by 𝒦₂ with c_{ℱ'₂} = c₂, the 91.10.7 pushout ℱ'₁
has Ext class ξ along the canonical trivialization of π1, and the connecting
map ∂ : Ext ℱ 𝒦₁ 1 ⟶ Ext ℱ 𝒦₃ 2 of the kernel sequence sends ξ to the
existence obstruction o(ℱ, 𝒦₃, c₃). -/

end ModuleExtension
end SheafOfModules.RingedSite.FirstOrderThickening
