/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Restriction-of-scalars pairs

A pair `(a, b)` for morphisms `X ⟶ Z ⟶ B` of algebraic spaces over a scheme
`S`, consisting of a morphism `a : T ⟶ B` and a morphism
`b : T ×_{a,B} Z ⟶ X` over `Z`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictScalars

/-- The canonical map of pullbacks induced by a map of test algebraic spaces. -/
def fiberMap {S : Scheme.{u}} {Z B T T' : AlgebraicSpace S}
    (g : Z ⟶ B) (a : T ⟶ B) (h : T' ⟶ T) :
    pullback (h ≫ a) g ⟶ pullback a g :=
  pullback.lift (pullback.fst (h ≫ a) g ≫ h) (pullback.snd (h ≫ a) g)
    (by simpa only [Category.assoc] using (pullback.condition (f := h ≫ a) (g := g)))

/-- A pair `(a, b)` consisting of a morphism `a : T ⟶ B` over `S` and a
morphism `b : T ×_{a,B} Z ⟶ X` over `Z`. -/
structure Pair {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z) (g : Z ⟶ B)
    (T : AlgebraicSpace S) where
  /-- The morphism `a : T ⟶ B` over `S`. -/
  a : T ⟶ B
  /-- The morphism `b : T ×_{a,B} Z ⟶ X` from the fibre product `pullback a g`. -/
  b : pullback a g ⟶ X
  /-- The morphism `b` lies over `Z`, i.e. the triangle `b ≫ f = pullback.snd a g`
  commutes. -/
  overZ : b ≫ f = pullback.snd a g

namespace Pair

/-- Build a restriction-of-scalars pair from a morphism `a : T ⟶ B`, a morphism
`b : T ×_{a,B} Z ⟶ X`, and the over-`Z` triangle. -/
def of {S : Scheme.{u}} {X Z B T : AlgebraicSpace S} {f : X ⟶ Z} {g : Z ⟶ B}
    (a : T ⟶ B) (b : pullback a g ⟶ X) (h : b ≫ f = pullback.snd a g) :
    Pair f g T where
  a := a
  b := b
  overZ := h

/-- A restriction-of-scalars pair consists of the over-`Z` triangle together with
the pullback cone identity on `T ×_{a,B} Z`. -/
theorem spec {S : Scheme.{u}} {X Z B T : AlgebraicSpace S} {f : X ⟶ Z} {g : Z ⟶ B}
    (p : Pair f g T) :
    p.b ≫ f = pullback.snd p.a g ∧
      pullback.fst p.a g ≫ p.a = pullback.snd p.a g ≫ g :=
  ⟨p.overZ, pullback.condition⟩

/-- The type of restriction-of-scalars pairs for a scheme `T` over `S`, recovered
as an algebraic space via `ofOver`. -/
abbrev over {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z) (g : Z ⟶ B)
    (T : Over S) :=
  Pair f g (ofOver T)

/-- The comparison `h × id_Z : T' ×_B Z ⟶ T ×_B Z` induced by `h : T' ⟶ T`. -/
def fiberMap {S : Scheme.{u}} {X Z B T T' : AlgebraicSpace S} {f : X ⟶ Z}
    {g : Z ⟶ B} (p : Pair f g T) (h : T' ⟶ T) :
    pullback (h ≫ p.a) g ⟶ pullback p.a g :=
  RestrictScalars.fiberMap g p.a h

end Pair

end AlgebraicGeometry.AlgebraicSpace.RestrictScalars
