/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.OpenImmersion

/-!
# Directed systems of compact-support étale pushforwards

The covariance diagrams, cocones, and colimit comparisons identifying `f_! F`
with a directed colimit of `f_{i,!}(F|_{X_i})` along an inclusion-directed
Zariski open covering of the source.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- The index type of a family of opens, equipped with the inclusion preorder
`i ≤ j ↔ U i ≤ U j`. Marked irreducible so the inclusion order is not
confused with a preorder on the raw index type. -/
irreducible_def OpensInclusionIndex {X : Scheme.{u}} {ι : Type v} (U : ι → X.Opens) : Type v :=
  (fun _ : ι → X.Opens ↦ ι) U

/-- The underlying index of an object of `OpensInclusionIndex U`. -/
def OpensInclusionIndex.asIndex {X : Scheme.{u}} {ι : Type v} {U : ι → X.Opens}
    (i : OpensInclusionIndex U) : ι :=
  Eq.mp (OpensInclusionIndex_def U) i

/-- Inclusion of opens induces a preorder on `OpensInclusionIndex U`. -/
instance instPreorderOpensInclusionIndex {X : Scheme.{u}} {ι : Type v}
    (U : ι → X.Opens) : Preorder (OpensInclusionIndex U) where
  le i j := U i.asIndex ≤ U j.asIndex
  le_refl i := le_rfl
  le_trans i j k := le_trans

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f]

variable {ι : Type v} (U : ι → X.Opens)

end AlgebraicGeometry.Scheme.Etale

end
