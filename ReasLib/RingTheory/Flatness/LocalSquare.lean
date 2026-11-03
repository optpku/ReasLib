/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat base change in a local square

@stack 0GEB
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x y

section

variable {R : Type u} {S : Type v} {R' : Type w} {S' : Type x}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S']
variable [algRS' : Algebra R S']
variable [towerRSS' : IsScalarTower R S S'] [towerRR'S' : IsScalarTower R R' S']
variable [localR : IsLocalRing R] [localS : IsLocalRing S]
variable [localR' : IsLocalRing R'] [localS' : IsLocalRing S']
variable [localRS : IsLocalHom (algebraMap R S)]
variable [localRR' : IsLocalHom (algebraMap R R')]
variable [localSS' : IsLocalHom (algebraMap S S')]
variable [localR'S' : IsLocalHom (algebraMap R' S')]
variable [noetherianR' : IsNoetherianRing R'] [noetherianS' : IsNoetherianRing S']
variable {M : Type y} [AddCommGroup M] [Module S M] [Module R M]
variable [towerRSM : IsScalarTower R S M] [finiteM : Module.Finite S M]

include algRS' towerRSS' towerRR'S'
include localR localS localR' localS' localRS localRR' localSS' localR'S'
include noetherianR' noetherianS' towerRSM finiteM

namespace Module.Flat.LocalSquare

end Module.Flat.LocalSquare

end
