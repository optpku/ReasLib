/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import ReasLib.CategoryTheory.InverseSystem.EventualRange
public import ReasLib.CategoryTheory.InverseSystem.Positive.IdealPower.Family.Multiplication
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stable ideal-power cohomology pieces

For a two-parameter ideal-power family, this leaf defines the exact-degree stable image

`N n = ⋂ m ≥ n, range (H^q(I ^ n F (m + 1)) ⟶ H^q(I ^ n F (n + 1)))`

as a `Submodule`, retaining the ambient `A`-module structure.  The cohomological degree `q` is an
unshifted parameter: applications at `H^(p+1)` and `H^p` are separate specializations.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.PNatInverseSystem.IdealPower

noncomputable section

universe u v w

namespace CategoryTheory.SiteModuleCohomology.IdealPower.Eventual

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]
variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

end CategoryTheory.SiteModuleCohomology.IdealPower.Eventual
