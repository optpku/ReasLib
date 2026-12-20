/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Explicit inverses of sectionwise bijective module-sheaf maps

The reverse section function searches the actual fiber of the specified map.
It selects a member only when that fiber is inhabited, and otherwise returns
the source module's zero. Bijectivity is used for the linearity and inverse
laws; it supplies no new section data to this function.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w r

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{r}} {M N : SheafOfModules.{w} R} (φ : M ⟶ N)

/-- Take a preimage from the actual section fiber, with zero outside the image. -/
def sectionPreimage (U : Cᵒᵖ) (y : N.val.obj U) : M.val.obj U := by
  classical
  exact if h : ∃ x : M.val.obj U, (φ.val.app U).hom x = y then h.choose else 0

/-- Outside the actual section image, the total preimage function returns zero. -/
theorem sectionPreimage_of_not_mem (U : Cᵒᵖ) (y : N.val.obj U)
    (hy : ¬ ∃ x : M.val.obj U, (φ.val.app U).hom x = y) :
    sectionPreimage φ U y = 0 := by
  classical
  simp only [sectionPreimage, dite_eq_right hy]

/-- On an inhabited fiber, the specified preimage function recovers its image. -/
theorem app_sectionPreimage (U : Cᵒᵖ) (y : N.val.obj U)
    (hy : ∃ x : M.val.obj U, (φ.val.app U).hom x = y) :
    (φ.val.app U).hom (sectionPreimage φ U y) = y := by
  classical
  dsimp [sectionPreimage]
  rw [dite_eq_left hy]
  exact hy.choose_spec

/-- Injectivity makes the selected preimage of an actual image the original section. -/
theorem sectionPreimage_app (U : Cᵒᵖ)
    (hφ : Function.Injective (φ.val.app U).hom) (x : M.val.obj U) :
    sectionPreimage φ U ((φ.val.app U).hom x) = x := by
  apply hφ
  exact app_sectionPreimage φ U _ ⟨x, rfl⟩

end SheafOfModules
