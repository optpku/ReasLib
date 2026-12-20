/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Sections with proper support on the small étale site

For a locally finite-type scheme morphism, sections of the abelian small-étale
direct image whose supports are proper over the base form additive subgroups
and a subfunctor satisfying the sheaf condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- A section of the abelian étale direct image has proper support over a base object
when its closed section support on the étale base change is proper over that object. -/
def HasProperSupport {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) : Prop :=
  ClosedSubset.IsProperOver (pullback.fst V.hom f)
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ)

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

end AlgebraicGeometry.Scheme.Etale

end
