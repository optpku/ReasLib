/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Invariant subobjects of a pre-relation

This module defines invariance under the source and target maps of a pre-relation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

variable {S : Scheme.{u}} {U : Over S}

/-- A subset is invariant under a pre-relation when the target of every related point whose
source lies in the subset also lies in the subset. -/
def IsSetInvariant (P : PreRelation U) (W : Set U.left) : Prop :=
  Set.MapsTo P.t.left.base (P.s.left.base ⁻¹' W) W

/-- An open subset is invariant when its underlying set is invariant. -/
def IsOpenInvariant (P : PreRelation U) (W : U.left.Opens) : Prop :=
  P.IsSetInvariant W

/-- A closed subscheme is invariant when its scheme-theoretic inverse images under the target
and source maps agree. -/
def IsClosedInvariant (P : PreRelation U) (Z : U.left.IdealSheafData) : Prop :=
  Z.comap P.t.left = Z.comap P.s.left

/-- A subobject is invariant when its pullbacks under the target and source maps agree. -/
def IsInvariant (P : PreRelation U) (Q : Subobject U.left) : Prop :=
  (Subobject.pullback P.t.left).obj Q = (Subobject.pullback P.s.left).obj Q

end AlgebraicGeometry.Scheme.PreRelation
