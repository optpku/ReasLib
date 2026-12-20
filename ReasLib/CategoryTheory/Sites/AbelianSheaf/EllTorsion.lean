/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion.Primary

/-!
# Local torsion annihilated by a fixed integer

For a natural number `ℓ`, `Sheaf.IsLocallyEllTorsion ℓ F` requires that each
section of an abelian sheaf `F` admit a cover on which every restriction of
that section is killed by multiplication by `ℓ`.
-/

@[expose] public section

open CategoryTheory Opposite

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- An abelian sheaf is locally `ℓ`-torsion if every section admits a cover
on which each restriction is annihilated by `ℓ`. -/
def IsLocallyEllTorsion (ℓ : ℕ) (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  ∀ (U : C) (sectionValue : F.obj.obj (op U)),
    ∃ cover : J.Cover U, ∀ arrow : cover.Arrow,
      ℓ • (F.obj.map arrow.f.op sectionValue) = 0

namespace IsLocallyEllTorsion

end IsLocallyEllTorsion

end CategoryTheory.Sheaf
