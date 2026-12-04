/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndZariski

/-!
# Ind-Zariski ring homomorphisms and composition

This module re-exports the ind-Zariski property for commutative ring maps,
which are presented as filtered colimits of local isomorphisms, along with
its universe-polymorphic version `RingHom.IndZariski.Raw`. It also re-exports
Mathlib's cross-reference attributes. The sections set up the ring and algebra
contexts for composition and scalar towers.
-/

@[expose] public section

universe u v w uA uB uC

namespace RingHom

namespace IndZariski.Raw

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

end

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

end

end IndZariski.Raw

namespace IndZariski

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

end

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

end

end IndZariski

end RingHom
