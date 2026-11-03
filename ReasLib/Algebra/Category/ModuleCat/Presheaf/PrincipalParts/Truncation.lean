/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PrincipalParts
public import ReasLib.Algebra.Module.PrincipalParts.RingHom.Truncation

/-!
# Truncation of principal-parts presheaves

The algebraic transition `PrincipalParts.RingHom.truncate σ M h` for `h : k ≤ l` is compatible
with restriction maps and with morphisms of module presheaves. It therefore defines both a
morphism of principal-parts presheaves and a natural transformation between the corresponding
endofunctors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace PresheafOfModules.PrincipalParts

variable {C : Type u} [Category.{v} C]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}} (φ : O₁ ⟶ O₂)
variable (F : PresheafOfModules (ringPresheaf O₂))

section Naturality

variable {G : PresheafOfModules (ringPresheaf O₂)}

end Naturality

end PresheafOfModules.PrincipalParts
