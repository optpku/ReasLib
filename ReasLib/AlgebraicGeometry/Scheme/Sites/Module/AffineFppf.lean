/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver.Spec
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorComplex
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian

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
