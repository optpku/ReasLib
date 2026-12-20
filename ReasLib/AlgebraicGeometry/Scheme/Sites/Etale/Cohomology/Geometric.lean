/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.PullbackIso

/-!
# Geometric étale cohomology

For a scheme over a field `k`, this module defines restriction of an abelian
étale sheaf to the base change to an algebraic closure of `k`. The restriction
is inverse image along the projection to the original scheme. The geometric
étale cohomology group in degree `j` is the cohomology of the restricted sheaf
on that base change.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- Restriction of an abelian small-étale sheaf to the geometric fibre, as inverse
image along `FieldExtension.toSource`. -/
abbrev etaleGeometricRestriction (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf (FieldExtension.baseChange k (AlgebraicClosure k) X.hom).smallEtaleTopology
      AddCommGrpCat.{u} :=
  (etaleAbelianSheafPullback
      (FieldExtension.toSource k (AlgebraicClosure k) X.hom)).obj F

/-- Unfolding of `etaleGeometricRestriction` as abelian small-étale inverse image along
the projection `X_k̄ ⟶ X`. -/
theorem geometricRestriction_eq (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) :
    etaleGeometricRestriction X F =
      (etaleAbelianSheafPullback
          (FieldExtension.toSource k (AlgebraicClosure k) X.hom)).obj F :=
  rfl

/-- Geometric étale cohomology `H^j(X_k̄, F|_{X_k̄})` of an abelian sheaf. -/
abbrev geometricEtaleHq (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) (j : ℕ) :
    AddCommGrpCat.{u} :=
  (Sheaf.functorH
      (FieldExtension.baseChange k (AlgebraicClosure k) X.hom).smallEtaleTopology j).obj
    (etaleGeometricRestriction X F)

/-- Unfolding of `geometricEtaleHq` as `Sheaf.functorH` of `etaleGeometricRestriction`. -/
theorem geometricEtaleHq_eq (X : SchemeOverField k)
    (F : Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}) (j : ℕ) :
    geometricEtaleHq X F j =
      (Sheaf.functorH
          (FieldExtension.baseChange k (AlgebraicClosure k) X.hom).smallEtaleTopology
          j).obj
        (etaleGeometricRestriction X F) :=
  rfl

variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.SchemeOverField
