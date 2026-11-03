/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap58.Lemma_58_5_2
public import stacks_project.Chap59.Definition_59_29_1_GeometricPoint
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {X : Scheme.{u}}

/-- Forget the finiteness component of a finite étale object, retaining its étale structure. -/
abbrev finiteEtaleToEtale (Y : Scheme.FiniteEtale X) : X.Etale :=
  (Scheme.FiniteEtale.toEtale X).obj Y

/-- The morphism of étale objects induced by a morphism in the finite étale category. -/
abbrev finiteEtaleToEtaleMap {Y Z : Scheme.FiniteEtale X} (f : Y ⟶ Z) :
    finiteEtaleToEtale Y ⟶ finiteEtaleToEtale Z :=
  (Scheme.FiniteEtale.toEtale X).map f

/-- The point of the small étale site determined by a geometric point. -/
noncomputable abbrev geometricPointEtalePoint (xbar : Scheme.GeometricPoint X) :
    (smallEtaleTopology X).Point :=
  @Scheme.pointSmallEtale X xbar.K xbar.field
    (@IsSepClosed.of_isAlgClosed xbar.K xbar.field xbar.isAlgClosed) xbar.hom

/-- The carrier of the geometric fiber of a finite étale object at a chosen geometric point. -/
abbrev finiteEtaleFiberObj (xbar : Scheme.GeometricPoint X)
    (Y : Scheme.FiniteEtale X) : Type u :=
  (@Scheme.FiniteEtale.fiber X xbar.K xbar.field xbar.isAlgClosed xbar.hom).obj Y

/-- The underlying set-valued view of the finite geometric-fiber functor. -/
noncomputable abbrev finiteEtaleFiber_underlying (xbar : Scheme.GeometricPoint X)
    (hfinite : ∀ Y : Scheme.FiniteEtale X, Finite (finiteEtaleFiberObj xbar Y)) :
    Scheme.FiniteEtale X ⥤ Type u :=
  @Scheme.FiniteEtale.fiber X xbar.K xbar.field xbar.isAlgClosed xbar.hom

end AlgebraicGeometry.Scheme.GeometricPoint
