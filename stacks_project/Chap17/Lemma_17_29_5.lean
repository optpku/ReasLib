/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.PrincipalParts.Sheafification
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.RingedSite.PrincipalParts.Sheafification

variable (X : TopCat.{u})
variable {O₁ O₂ : (Opens X)ᵒᵖ ⥤ CommRingCat.{u}}
variable (phi : O₁ ⟶ O₂)
variable (F : PresheafOfModules (ringPresheaf O₂)) (k : ℕ)

/- Lemma 17.29.5 (0G3U): sheafifying sectionwise principal parts agrees with taking principal
parts after sheafifying the two ring presheaves and the module presheaf. -/

end SheafOfModules.RingedSite.PrincipalParts.Sheafification
