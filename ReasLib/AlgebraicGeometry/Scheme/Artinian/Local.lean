/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Spectra of local Artinian rings

A scheme is the spectrum of a local Artinian ring when it is affine and its ring of
global sections is a local Artinian ring.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A scheme is the spectrum of a local Artinian ring when it is affine and
`Γ(X, ⊤)` is a local Artinian ring. -/
class IsSpecLocalArtinian (X : Scheme.{u}) : Prop extends IsAffine X where
  /-- Global sections form an Artinian ring. -/
  [isArtinianRing_Γ : IsArtinianRing Γ(X, ⊤)]
  /-- Global sections form a local ring. -/
  [isLocalRing_Γ : IsLocalRing Γ(X, ⊤)]

attribute [instance] IsSpecLocalArtinian.isArtinianRing_Γ
attribute [instance] IsSpecLocalArtinian.isLocalRing_Γ

end AlgebraicGeometry
