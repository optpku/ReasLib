/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication.Perfect
public import ReasLib.RingTheory.EssentialFiniteness
public import ReasLib.RingTheory.Smooth.EssSmooth

/-!
# Smoothness from finite Tor dimension of the diagonal

Theorems in this leaf recognize smooth and essentially smooth algebras from
flatness and finite Tor dimension of tensor-square multiplication.

@stack 0FCW
@stack 0FCX
-/

@[expose] public section

universe u v

namespace RingHom

namespace DiagonalIsPerfect

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [IsNoetherianRing B]

end DiagonalIsPerfect

section EssentiallySmooth

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
variable [IsNoetherianRing A] [IsNoetherianRing B]

end EssentiallySmooth

section Smooth

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]

end Smooth

end RingHom

namespace Algebra

section EssentiallySmooth

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [Algebra.EssFiniteType A B] [Module.Flat A B]

end EssentiallySmooth

section Smooth

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [Algebra.FiniteType A B] [Module.Flat A B]

end Smooth

end Algebra
