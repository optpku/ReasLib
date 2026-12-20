/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.CompleteIntersection.OverField

/-!
# Complete-intersection schemes over a field

This module relates complete-intersection conditions on a scheme over a field to
conditions on affine coordinate algebras and local rings.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

namespace AffineOpen

/-- An affine open of a scheme over `k` is a local complete intersection when its
canonical section algebra over `k` is a local complete intersection. -/
def IsLocalCompleteIntersection
    (X : SchemeOverField k) (U : X.left.affineOpens) : Prop :=
  _root_.IsLocalCompleteIntersection k (Scheme.Hom.sectionsAlgOverSpec X.hom U)

/-- An affine open of a scheme over `k` is a global complete intersection when its
canonical section algebra over `k` is a global complete intersection. -/
def IsGlobalCompleteIntersection
    (X : SchemeOverField k) (U : X.left.affineOpens) : Prop :=
  _root_.IsGlobalCompleteIntersection k (Scheme.Hom.sectionsAlgOverSpec X.hom U)

end AffineOpen

/-- A point has an affine local-complete-intersection neighborhood if it lies in an affine open
whose canonical coordinate algebra is a local complete intersection over the base field. -/
def HasAffineLocalCompleteIntersectionNeighborhood
    (X : SchemeOverField k) (x : X.left) : Prop :=
  ∃ U : X.left.affineOpens, x ∈ (U : X.left.Opens) ∧
    AffineOpen.IsLocalCompleteIntersection X U

/-- A scheme over a field has affine local-complete-intersection neighborhoods when every point
has such a neighborhood. -/
def HasAffineLocalCompleteIntersectionNeighborhoods
    (X : SchemeOverField k) : Prop :=
  ∀ x : X.left, HasAffineLocalCompleteIntersectionNeighborhood X x

/-- A point has an affine global-complete-intersection neighborhood if it lies in an affine open
whose canonical coordinate algebra is a global complete intersection over the base field. -/
def HasAffineGlobalCompleteIntersectionNeighborhood
    (X : SchemeOverField k) (x : X.left) : Prop :=
  ∃ U : X.left.affineOpens, x ∈ (U : X.left.Opens) ∧
    AffineOpen.IsGlobalCompleteIntersection X U

/-- A scheme over a field has affine global-complete-intersection neighborhoods when every point
has such a neighborhood. -/
def HasAffineGlobalCompleteIntersectionNeighborhoods
    (X : SchemeOverField k) : Prop :=
  ∀ x : X.left, HasAffineGlobalCompleteIntersectionNeighborhood X x

/-- A scheme over a field has complete-intersection stalks when each canonical stalk algebra is
a complete intersection over the base field. -/
def HasCompleteIntersectionStalks (X : SchemeOverField k) : Prop :=
  ∀ x : X.left, Algebra.IsCompleteIntersectionOver k (stalkRing X x)

end AlgebraicGeometry.SchemeOverField
