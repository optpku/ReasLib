/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.KernelCategory

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

/-- The fibre of a smooth proper morphism over a `k`-rational section `σ : Spec k ⟶ S`,
as the pullback `Y ×_S Spec k`. -/
noncomputable def FourierMukaiObject.fiberOver
    {k : Type u} [Field k] {S : Scheme.{u}} (hS : S ⟶ Spec (.of k))
    (σ : Spec (.of k) ⟶ S) (hσ : σ ≫ hS = 𝟙 _)
    (Y : FourierMukaiObject S) :
    FourierMukaiObject (Spec (.of k)) := by
  letI : Smooth Y.hom := Y.smooth
  letI : IsProper Y.hom := Y.proper
  exact FourierMukaiObject.mk (pullback Y.hom σ) (pullback.snd Y.hom σ)
    inferInstance inferInstance

