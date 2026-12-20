/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring homomorphisms lifting residue-field maps

This file packages the property that a ring homomorphism pulls a specified
target prime back to a specified source prime and induces a prescribed map
between their residue fields.
-/

@[expose] public section

universe u v w

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- A ring homomorphism is a residue lift from `p` to `q` when it pulls `q`
back to `p` and induces the prescribed residue-field map. -/
@[stacks 08HR "ring homomorphism lifting a residue-field map"]
def IsResidueLift (f : A →+* B) (p : PrimeSpectrum A) (q : PrimeSpectrum B)
    (τ : p.asIdeal.ResidueField →+* q.asIdeal.ResidueField) : Prop :=
  ∃ hpq : p.asIdeal = Ideal.comap f q.asIdeal,
    Ideal.ResidueField.map p.asIdeal q.asIdeal f hpq = τ

namespace IsResidueLift

end IsResidueLift

namespace ResiduePoint

variable {R : Type u} {A : Type v} {S : Type w}
variable [CommRing R] [CommRing A] [CommRing S]
variable [Algebra R A] [Algebra R S]

end ResiduePoint

end RingHom
