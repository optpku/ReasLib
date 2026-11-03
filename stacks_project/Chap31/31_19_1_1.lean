/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient

open CategoryTheory Opposite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable (I : Subobject (unitModule J 𝒪)) (n : ℕ)

/- 31.19.1.1: the pushforward degree-`n` piece `i_* 𝒞_{Z/X,n}` of the normal cone of an
immersion with ideal sheaf `ℐ` is the intrinsic graded piece
`ker(𝒪 / ℐ ^ (n + 1) ⟶ 𝒪 / ℐ ^ n)`. -/

end SheafOfModules.RingedSite
