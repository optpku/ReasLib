/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Formally smooth, étale, and unramified functor transformations

A natural transformation of functors on schemes over a base is formally smooth,
formally étale, or formally unramified according as every solid commutative square
against an affine first-order thickening admits a dotted lift, a unique dotted lift,
or at most one dotted lift.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

/-- Restriction along an over-morphism paired with the component of a transformation
at the thickened object. -/
def liftPair {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type v} (a : F ⟶ G)
    {T T' : Over S} (i : T ⟶ T') :
    F.obj (op T') → F.obj (op T) × G.obj (op T') :=
  fun x' ↦ (F.map (op i) x', a.app (op T') x')

/-- A transformation of functors on schemes over `S` is formally smooth when every
solid commutative square against an affine first-order thickening admits a dotted
lift. -/
class FormallySmooth {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type v} (a : F ⟶ G) : Prop where
  /-- Every compatible pair of sections against an affine first-order thickening lifts. -/
  exists_lift : ∀ {T T' : Over S} [IsAffine T.left] [IsAffine T'.left] (i : T ⟶ T')
    [IsFirstOrderThickening i.left] (x : F.obj (op T)) (y : G.obj (op T')),
    a.app (op T) x = G.map (op i) y → ∃ x' : F.obj (op T'), liftPair a i x' = (x, y)

/-- A transformation of functors on schemes over `S` is formally étale when every
solid commutative square against an affine first-order thickening admits a unique
dotted lift. -/
class FormallyEtale {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type v} (a : F ⟶ G) : Prop where
  /-- Every compatible pair of sections against an affine first-order thickening lifts uniquely. -/
  unique_lift : ∀ {T T' : Over S} [IsAffine T.left] [IsAffine T'.left] (i : T ⟶ T')
    [IsFirstOrderThickening i.left] (x : F.obj (op T)) (y : G.obj (op T')),
    a.app (op T) x = G.map (op i) y → ∃! x' : F.obj (op T'), liftPair a i x' = (x, y)

/-- A transformation of functors on schemes over `S` is formally unramified when every
solid commutative square against an affine first-order thickening admits at most one
dotted lift. -/
class FormallyUnramified {S : Scheme.{u}} {F G : (Over S)ᵒᵖ ⥤ Type v} (a : F ⟶ G) : Prop where
  /-- The pairing map along every affine first-order thickening is injective. -/
  injective_lift : ∀ {T T' : Over S} [IsAffine T.left] [IsAffine T'.left] (i : T ⟶ T')
    [IsFirstOrderThickening i.left], Function.Injective (liftPair a i)

namespace FormallySmooth

end FormallySmooth

namespace FormallyEtale

end FormallyEtale

namespace FormallyUnramified

end FormallyUnramified

end AlgebraicGeometry.Scheme.Over
