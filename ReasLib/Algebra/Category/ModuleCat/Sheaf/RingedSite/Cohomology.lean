/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology presheaves of modules on a ringed site

The primary objects are module-valued right derived functors of the canonical inclusion from
module sheaves to module presheaves.  Forgetting the module structure recovers the ordinary
cohomology presheaf of the underlying additive sheaf.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v

namespace SheafOfModules

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}

section LeftExact

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]

/- The sheaf-to-presheaf inclusion of module sheaves preserves finite limits.  This
   is the categorical left-exactness assertion used by the source lemma. -/
@[stacks 01ER "left exact inclusion of module sheaves into module presheaves"]
theorem forget_preservesFiniteLimits
    (𝒪 : Sheaf J RingCat.{max u v}) :
    PreservesFiniteLimits (forget 𝒪) := by
  infer_instance

/- Bundled left-exact view of the same inclusion, for clients which need the
   source functor together with its finite-limit certificate. -/
@[stacks 01ER "bundled left exact module-sheaf inclusion"]
noncomputable def forgetLeftExact
    (𝒪 : Sheaf J RingCat.{max u v}) :
    SheafOfModules 𝒪 ⥤ₗ PresheafOfModules 𝒪.obj :=
  LeftExactFunctor.of (forget 𝒪)

end LeftExact

/-- The degree-`p` module-valued cohomology-presheaf functor on a ringed site. -/
@[stacks 06YK "module-valued cohomology presheaf functor"]
abbrev cohomologyPresheafFunctor (𝒪 : Sheaf J RingCat.{max u v}) (p : ℕ) :
    SheafOfModules 𝒪 ⥤ PresheafOfModules 𝒪.obj :=
  (forget 𝒪).rightDerived p

/-- The module-valued cohomology presheaf of one module sheaf. -/
abbrev cohomologyPresheaf
    (𝒪 : Sheaf J RingCat.{max u v}) (F : SheafOfModules 𝒪) (p : ℕ) :
    PresheafOfModules 𝒪.obj :=
  (cohomologyPresheafFunctor 𝒪 p).obj F

/-- Module cohomology evaluated at one object of the site, with its additive structure retained. -/
abbrev cohomologyAtObjectFunctor
    (𝒪 : Sheaf J RingCat.{max u v}) (p : ℕ) (U : C) :
    SheafOfModules 𝒪 ⥤ AddCommGrpCat.{max u v} :=
  cohomologyPresheafFunctor 𝒪 p ⋙
    PresheafOfModules.toPresheaf 𝒪.obj ⋙
      (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj (op U)

section Comparison

variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat]
variable [HasExt (Sheaf J AddCommGrpCat)]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

end Comparison

end SheafOfModules
