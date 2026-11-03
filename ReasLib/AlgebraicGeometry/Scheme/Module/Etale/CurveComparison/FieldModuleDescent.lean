/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.FieldTheory.Galois.Profinite
public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldModuleDescent
variable (k : Type u) [Field k]
variable (R : Type (u + 1)) [Ring R]

/-- The specified geometric point of Spec k. -/
def pointHom : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- Its actual small-etale point. -/
abbrev point := Scheme.pointSmallEtale (pointHom k)

variable (M : DiscreteModuleCat R Gal(AlgebraicClosure k/k))

variable {M}

end FieldModuleDescent
