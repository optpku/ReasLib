/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver.Spec
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Abelian sheaves on the big affine fppf site

For a commutative ring `A`, `AffineFppf.AbelianSheaf A` is the category of
abelian-group-valued sheaves on the big affine fppf site over `Spec A`.
The functor `AffineFppf.globalSections A` forgets to the underlying presheaf
and evaluates it at the identity affine scheme over `Spec A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Opposite ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineFppf

/-- Abelian-group-valued sheaves on the affine fppf site over `Spec A`. -/
abbrev AbelianSheaf (A : CommRingCat.{u}) :=
  Sheaf (bigAffineFppfTopology (Spec A)) AddCommGrpCat.{u}

/-- Evaluation at the identity affine scheme on the affine-fppf site. -/
abbrev globalSections (A : CommRingCat.{u}) : AbelianSheaf A ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf (bigAffineFppfTopology (Spec A)) AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ _).obj (op (AffineOver.specId A))

end AlgebraicGeometry.Scheme.AffineFppf
