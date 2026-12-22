/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Ideal
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Instances
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.RingTheory.LocalRing.IdealQuotient
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Disjoint

/-!
# Power series morphisms in `CompleteLocalAlgCat`

A morphism `f : R ⟶ S` exhibits `S` as a finite-variable power series ring over `R`
when, after an isomorphism of complete local algebras, it becomes the canonical
coefficient inclusion `R.mvPowerSeriesC n`.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

/-- `I ⧸ m_R I` is a `k`-vector space via the residue identification of `R`. -/
noncomputable instance instModule_idealSmulQuot {R : CompleteLocalAlgCat Λ k}
    {I : Ideal R.carrier} : Module k (idealSmulQuot I) :=
  Module.compHom (idealSmulQuot I) R.residueFieldIso.symm.toRingHom

end CompleteLocalAlgCat
