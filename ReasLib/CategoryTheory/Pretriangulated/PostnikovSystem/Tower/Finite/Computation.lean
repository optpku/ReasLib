/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Triangle
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Finite.Construction
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Finite.Index
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Triangle

/-!
# Computations for Finite Restrictions of Postnikov Towers

This leaf identifies every object and structural map of the canonical finite
restriction with the corresponding component of the sequential tower.
-/

@[expose] public section

open CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- Truncating a successor finite row recovers the preceding finite row. -/
@[simp, stacks 0D8Z "successor compatibility of finite Postnikov rows"]
theorem row_succ_δ₀ (T : Tower D) (n : ℕ) :
    (T.row (n + 1)).δ₀ = T.row n := rfl

/-- The reversed finite row of length zero consists only of the zeroth tower object. -/
@[simp]
theorem row_zero (T : Tower D) :
    T.row 0 = ComposableArrows.mk₀ (T.X 0) := rfl

namespace Finite

omit [Limits.HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)]
  [Pretriangulated D] in
private theorem triangle_mk_transport_third {A B C C' : D} (h : C = C')
    (f : A ⟶ B) (g : B ⟶ C') (k : C' ⟶ A⟦(1 : ℤ)⟧) :
    Triangle.mk f (g ≫ eqToHom h.symm) (eqToHom h ≫ k) = Triangle.mk f g k := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

end Finite

end CategoryTheory.PostnikovSystem.Tower
