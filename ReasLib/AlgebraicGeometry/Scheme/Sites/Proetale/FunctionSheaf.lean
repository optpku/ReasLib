/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.WeaklyEtale.Point
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProEtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Cohomology.ZeroDimensional

/-!
# Function sheaves on the small pro-étale site

The abelian sheaf of all point-set maps into an abelian group, the comparison
from the constant sheaf, and the sheaf cokernel of that comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

/-- The presheaf on `X.ProEt` sending `U` to the abelian group of all maps of
points `U.left → A`. -/
def functionPresheaf (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj U := AddCommGrpCat.of (U.unop.left → A)
  map f := AddCommGrpCat.ofHom
    (AddMonoidHom.pi fun y ↦ Pi.evalAddMonoidHom (fun _ ↦ A) (f.unop.left y))
  map_id U := by
    ext g y
    rfl
  map_comp f g := by
    ext h y
    rfl

/-- The presheaf morphism sending a coefficient to the corresponding constant
function. -/
def constantToFunctionPresheaf (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A] :
    (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of A) ⟶ functionPresheaf X A where
  app U := AddCommGrpCat.ofHom (Pi.constAddMonoidHom U.unop.left A)
  naturality U V f := by
    ext a
    rfl

end AlgebraicGeometry.Scheme.ProEt
