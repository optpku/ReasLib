/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.BigQuasicoherent
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Properties
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped SheafOfModules.RingedSite

universe u v w

/- Lemma 35.10.4 (1): a coproduct of quasicoherent modules on a big standard
site is quasicoherent. -/

/- Lemma 35.10.4 (2): quasicoherent modules on a big standard site are closed
under colimits of every universe-compatible shape. -/

/- Lemma 35.10.4 (3): quasicoherent modules on a big standard site are closed
under cokernels. -/

/- Lemma 35.10.4 (4): quasicoherent modules on a big standard site are closed
under extensions. -/

section

variable (S : AlgebraicGeometry.Scheme.{u}) (τ : AlgebraicGeometry.StandardTopology)

/- Lemma 35.10.4 (5): the tensor product of two quasicoherent modules on a big
standard site is quasicoherent. -/

end

/- Lemma 35.10.4 (6): internal Hom from a finite locally free module to a
quasicoherent module on a big standard site is quasicoherent. -/

