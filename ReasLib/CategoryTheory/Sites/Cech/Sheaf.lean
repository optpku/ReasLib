/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Cech.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech cohomology on abelian sheaves

This leaf owns the sheaf-level view of the additive Čech cohomology construction.  The
construction is defined directly from the reusable slice Čech complex, so later developments do
not need to import a numbered chapter merely to obtain its degreewise functor or its standard
acyclicity consequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w}
variable [Limits.HasFiniteProducts (Over U)]
variable [HasProducts AddCommGrpCat.{v}]

/-- The degree-`p` Čech cohomology functor of a covering family, restricted from abelian
presheaves to abelian sheaves. -/
@[stacks 03AW "Čech cohomology functor on abelian sheaves"]
noncomputable def cechCohomologyOnSheaves
    (J : GrothendieckTopology C) (family : ι → Over U) (p : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙
    (cechComplexOnPresheaves U family ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) p)

end CategoryTheory
