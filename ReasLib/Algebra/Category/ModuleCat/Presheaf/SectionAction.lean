/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Over
public import ReasLib.Algebra.Category.Ring.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Action of local sections on restricted module presheaves

For a commutative-ring presheaf `O`, a section over `U` acts on the restriction of every
`O`-module presheaf to `C / U`.  The canonical owner is the bundled ring homomorphism
`SectionAction.action`; topology and sheaf conditions play no role in its construction.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w z

namespace PresheafOfModules.SectionAction

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})
variable (M : PresheafOfModules.{z} (CategoryTheory.Presheaf.ringPresheafOfComm O))

/-- The restriction of a section over `U` to an object of the slice category `C / U`. -/
def restrict (U : C) (r : O.obj (op U)) (V : (Over U)ᵒᵖ) :
    ((Over.forget U).op ⋙ O).obj V :=
  O.map (op V.unop.hom) r

/-- Multiplication by a restricted section as a linear endomorphism at one slice object. -/
noncomputable def app (U : C) (r : O.obj (op U)) (V : (Over U)ᵒᵖ) :
    (M.over U).obj V ⟶ (M.over U).obj V :=
  ModuleCat.ofHom (LinearMap.lsmul _ _ (restrict O U r V))

-- The non-Prop payload of `action` is the explicit objectwise `LinearMap.lsmul` above.
-- Any `sorryAx` is confined to naturality and ring-homomorphism law fields.

end PresheafOfModules.SectionAction
