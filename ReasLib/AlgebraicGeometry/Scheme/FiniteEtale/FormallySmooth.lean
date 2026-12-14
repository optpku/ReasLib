/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Purity
public import ReasLib.RingTheory.Depth
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.RingTheory.Smooth.Adic.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Adic formal smoothness and finite étale purity

This module gathers the imports for studying purity of finite étale covers
along formally smooth local ring maps. It exposes formal smoothness for the
adic topology on the target, depth in terms of regular sequences, and
Krull dimension and local ring homomorphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u

namespace AlgebraicGeometry.Scheme

variable {A B : Type u} [CommRing A] [CommRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [IsLocalRing A] [IsLocalRing B]
variable [Algebra A B] [IsLocalHom (algebraMap A B)]

end AlgebraicGeometry.Scheme
