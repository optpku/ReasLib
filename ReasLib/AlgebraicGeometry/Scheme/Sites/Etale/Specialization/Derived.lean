/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import Mathlib.Algebra.Category.Grp.AB

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

section ExactSections

variable {S : Scheme.{u}}
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [IsGrothendieckAbelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})]

/-- The geometric stalk as a bundled exact functor on abelian étale sheaves. -/
def etaleStalkExact (s : GeometricPoint S) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ₑ AddCommGrpCat.{u + 1} :=
  ⟨s.toSmallEtalePoint.sheafFiber,
    ⟨@GrothendieckTopology.Point.instPreservesFiniteLimitsSheafSheafFiberOfLocallySmallOfHasFiniteLimitsOfAB5OfSize
        S.Etale inferInstance S.smallEtaleTopology s.toSmallEtalePoint
        AddCommGrpCat.{u + 1} inferInstance inferInstance (locallySmall_self S.Etale) inferInstance
        (AB5OfSize_shrink.{u, u, u + 1, u + 1} AddCommGrpCat.{u + 1}),
      (inferInstance : PreservesFiniteColimits
        (s.toSmallEtalePoint.sheafFiber (A := AddCommGrpCat.{u + 1})))⟩⟩

end ExactSections

end AlgebraicGeometry.Scheme

end
