/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Monoid
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded tensor algebra on a ringed site

The tensor-power sheaves, concatenation morphisms, and degree-zero section assemble into an
`ℕ`-graded algebra sheaf.  This is the sectionwise presentation used by local-section APIs;
`TensorPower.Monoid` owns the canonical Mathlib `Mon (GradedObject ...)` presentation.  The
construction is topology-independent and does not install any local monoidal or module instances.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

end SheafOfModules.RingedSite.TensorPower
