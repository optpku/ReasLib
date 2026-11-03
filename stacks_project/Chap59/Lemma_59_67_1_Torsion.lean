/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AbelianSheaf.EllPowerTorsion

/-!
# Locally ℓ-power torsion abelian sheaves

An abelian sheaf is locally ℓ-power torsion when every section is annihilated by
a power of ℓ after restriction along some cover.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Sheaf

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

/- Locally `ℓ`-power torsion is the canonical coefficient predicate. -/
abbrev IsLocallyEllPowerTorsion {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} (ℓ : ℕ)
    (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  IsLocallyPPowerTorsion ℓ F

#check (CategoryTheory.Sheaf.IsLocallyPPowerTorsion :
  ∀ {C : Type u} [Category.{v} C] {J : GrothendieckTopology C},
    ℕ → Sheaf J AddCommGrpCat.{w} → Prop)

/- Coverwise power annihilation characterizes the coefficient predicate. -/

/- Sectionwise power annihilation implies local power torsion. -/

/- Positive `ℓ` makes local power torsion imply local finite-order torsion. -/

end CategoryTheory.Sheaf

end
