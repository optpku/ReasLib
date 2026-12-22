/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-! # Pullback of rational functions along morphisms preserving dense opens -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- A morphism of algebraic spaces preserves dense opens when the pullback of every
dense open subspace remains dense. -/
def PreservesDenseOpens {X Y : AlgebraicSpace S} (f : Y ⟶ X) : Prop :=
  ∀ (U : smallZariskiSite X), IsDense U.hom → IsDense (domainInfFst f U.hom)

end AlgebraicGeometry.AlgebraicSpace
