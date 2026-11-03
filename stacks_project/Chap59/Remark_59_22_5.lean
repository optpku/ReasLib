/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Cohomology.Derived
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf

noncomputable section

universe u v w

section

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]
variable [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{w})]

/- Remark 59.22.5 (1): Since `S` is a final object, the cohomology groups on the
right-hand side are the right-derived functors of global sections. -/

end

/- Remark 59.22.5 (2): For any object `f : U ⟶ S` of the site, the cohomology
of the pullback of a quasicoherent module is identified with the objectwise
cohomology of its associated big-site sheaf. -/

/- Remark 59.22.5 (3): The objectwise comparison holds on the small étale site. -/

