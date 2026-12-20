/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive structure on sections of module presheaves

Compatible sections of a module presheaf form an additive commutative group under pointwise
operations.  This file exposes that structure directly on `PresheafOfModules.sections`, together
with the evaluation and functoriality API needed by sheaf-level consumers.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- Compatible sections of a module presheaf carry the pointwise additive commutative group
structure. -/
@[instance]
noncomputable instance instSectionsAddCommGroup (M : PresheafOfModules.{z} R) :
    AddCommGroup M.sections :=
  @AddSubgroup.toAddCommGroup (∀ X, M.presheaf.obj X) _
    (AddGrpCat.sectionsAddSubgroup
      (M.presheaf ⋙ forget₂ AddCommGrpCat.{z} AddGrpCat.{z}))

namespace sections

variable (M : PresheafOfModules.{z} R)

end sections

end PresheafOfModules
