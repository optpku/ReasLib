/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.ZerothOrder

/-!
# Zeroth principal parts of module presheaves

Objectwise zeroth principal parts assemble into a presheaf canonically isomorphic to the original
module presheaf.  The comparison is natural in the module presheaf, hence gives an isomorphism of
endofunctors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts.ZerothOrder

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}
variable (phi : O₁ ⟶ O₂) (F : PresheafOfModules (ringPresheaf O₂))

section Naturality

variable {F G : PresheafOfModules (ringPresheaf O₂)}

end Naturality

end PresheafOfModules.PrincipalParts.ZerothOrder
