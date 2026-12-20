/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Points

/-!
# Comparison for successive restrictions of a groupoid scheme

This module constructs the canonical comparison morphism for successive restrictions and proves
that both squares in its comparison diagram are pullbacks.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The two original arrows over the middle pullback give a composable pair after inverting
the first arrow. -/
theorem restrictionComparisonComposable {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.U) (g' : U'' ⟶ U') :
    (pullback.snd (pullback.snd g G.t ≫ G.s)
          (pullback.snd (g' ≫ g) G.t ≫ G.s) ≫
        pullback.snd (g' ≫ g) G.t) ≫ G.s =
      ((pullback.fst (pullback.snd g G.t ≫ G.s)
          (pullback.snd (g' ≫ g) G.t ≫ G.s) ≫
        pullback.snd g G.t) ≫ G.i) ≫ G.t := by
  let a := pullback.snd g G.t ≫ G.s
  let b := pullback.snd (g' ≫ g) G.t ≫ G.s
  calc
    (pullback.snd a b ≫ pullback.snd (g' ≫ g) G.t) ≫ G.s = pullback.snd a b ≫ b := by
      simp [a, b, Category.assoc]
    _ = pullback.fst a b ≫ a := by
      simpa using (show pullback.fst a b ≫ a = pullback.snd a b ≫ b from pullback.condition).symm
    _ = ((pullback.fst a b ≫ pullback.snd g G.t) ≫ G.i) ≫ G.t := by
      simp [a, Category.assoc, G.inverse_target]

/-- Precomposing a pointwise groupoid composite agrees with composing the precomposed arrows. -/
theorem comp_compose {S : Scheme.{u}} (G : GroupoidScheme S) {T T' : Over S}
    (m : T' ⟶ T) (a b : T ⟶ G.R)
    (h : a ≫ G.s = b ≫ G.t)
    (h' : (m ≫ a) ≫ G.s = (m ≫ b) ≫ G.t) :
    m ≫ G.compose a b h = G.compose (m ≫ a) (m ≫ b) h' := by
  -- Compare the two lifts into the composability pullback before composing with `G.c`.
  unfold GroupoidScheme.compose
  have hLift :
      m ≫ pullback.lift a b h = pullback.lift (m ≫ a) (m ≫ b) h' := by
    apply pullback.hom_ext
    · calc
        m ≫ pullback.lift a b h ≫ pullback.fst G.s G.t = m ≫ a := by
          simpa [Category.assoc] using
            congrArg (fun k ↦ m ≫ k) (pullback.lift_fst a b h)
        _ = pullback.lift (m ≫ a) (m ≫ b) h' ≫ pullback.fst G.s G.t := by
          symm
          exact pullback.lift_fst (m ≫ a) (m ≫ b) h'
    · calc
        m ≫ pullback.lift a b h ≫ pullback.snd G.s G.t = m ≫ b := by
          simpa [Category.assoc] using
            congrArg (fun k ↦ m ≫ k) (pullback.lift_snd a b h)
        _ = pullback.lift (m ≫ a) (m ≫ b) h' ≫ pullback.snd G.s G.t := by
          symm
          exact pullback.lift_snd (m ≫ a) (m ≫ b) h'
  simpa [Category.assoc] using congrArg (fun k ↦ k ≫ G.c) hLift

/-- The square formed by the two source maps from the pullback of successive
restrictions is cartesian. -/
theorem restrictionComparisonRightIsPullback {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.U) (g' : U'' ⟶ U') :
    IsPullback
      (pullback.snd (pullback.snd g G.t ≫ G.s)
        (pullback.snd (g' ≫ g) G.t ≫ G.s))
      (pullback.fst (pullback.snd g G.t ≫ G.s)
        (pullback.snd (g' ≫ g) G.t ≫ G.s))
      (pullback.snd (g' ≫ g) G.t ≫ G.s)
      (pullback.snd g G.t ≫ G.s) :=
  (IsPullback.of_hasPullback
    (pullback.snd g G.t ≫ G.s)
    (pullback.snd (g' ≫ g) G.t ≫ G.s)).flip

end AlgebraicGeometry.GroupoidScheme
