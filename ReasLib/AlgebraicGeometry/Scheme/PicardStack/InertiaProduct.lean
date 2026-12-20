/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Basic.Objects
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.Scheme.PicardStack

/-!
# Multiplicative group times the Picard stack

The representable stack of `𝔾ₘ[S]` and the explicit product stack
`𝔾ₘ[S] ×_S Pic_{X/S}`, together with the comparison from inertia.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Picard

/-- Transport global units of `X_T` to global units of `T` by the structure-sheaf isomorphism. -/
def unitsRestrict {X S : Scheme.{u}} (f : X ⟶ S)
    [Scheme.Hom.IsIsoBaseChangeStructurePushforward f] (T : Over S)
    (u : Γ(pullback f T.hom, ⊤)ˣ) : Γ(T.left, ⊤)ˣ :=
  let φ := (pullback.snd f T.hom).commRingSheafPushforwardMap
  Units.map ((CategoryTheory.inv φ).hom.app
    (Opposite.op (⊤ : T.left.Opens))).hom.toMonoidHom u

end AlgebraicGeometry.Picard

namespace AlgebraicGeometry

end AlgebraicGeometry
