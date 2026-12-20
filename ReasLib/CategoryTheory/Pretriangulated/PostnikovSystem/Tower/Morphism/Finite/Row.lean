/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Finite.Computation
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Morphism.Basic

/-!
# Finite-Row Restrictions of Postnikov-Tower Morphisms

This leaf restricts a componentwise tower morphism to each reversed finite row
and provides recursive and pointwise computation rules.
-/

@[expose] public section

open CategoryTheory.ComposableArrows
open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower.Hom

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {T T' T'' : Tower D}

namespace Core

/-- Internal components of finite-row restriction, synchronized with `Tower.Core.rows`. -/
def rowApp (f : Hom T T') :
    (n : ℕ) → ∀ i : Fin (n + 1), (T.row n).obj i ⟶ (T'.row n).obj i
  | 0 => fun i => Fin.cases (f.xMap 0) (fun j => Fin.elim0 j) i
  | n + 1 => fun i => Fin.cases (f.xMap (n + 1)) (rowApp f n) i

end Core

end CategoryTheory.PostnikovSystem.Tower.Hom
