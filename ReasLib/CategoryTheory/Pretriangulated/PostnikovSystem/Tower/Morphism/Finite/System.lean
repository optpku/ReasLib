/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Triangle
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Morphism.Finite.Row
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Morphism.Triangle

/-!
# Finite-System Restrictions of Postnikov-Tower Morphisms

This leaf restricts a tower morphism to the canonical finite Postnikov systems
and exposes clean recursive and pointwise component computations.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower.Hom

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {T T' T'' : Tower D}

namespace Core

private theorem rowApp_heq (f : Hom T T') (n : ℕ) (i : Fin (n + 1)) :
    HEq (rowApp f n i) (f.xMap (Tower.Finite.index i)) := by
  induction n with
  | zero =>
      refine Fin.cases ?_ (fun j => Fin.elim0 j) i
      rfl
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change HEq (rowApp f n j) (f.xMap (Tower.Finite.index j.succ))
        have h : Tower.Finite.index j.succ = Tower.Finite.index j := by
          simp only [Tower.Finite.index, Fin.val_rev, Fin.val_succ]
          omega
        rw [h]
        exact ih j

end Core

end CategoryTheory.PostnikovSystem.Tower.Hom
