/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.KernelCategory

/-!
# Rational fibers of Fourier–Mukai objects

Given a scheme `S` over a field `k` and a `k`-rational point of `S`,
`FourierMukaiObject.fiberOver` pulls a smooth proper scheme over `S` back to
`Spec k`. Smoothness and properness are preserved by this base change, so the
fiber is a Fourier–Mukai object over `Spec k`.
-/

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

