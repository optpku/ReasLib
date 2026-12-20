/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Ideal.Over

/-!
# Étale algebras over the complement of a closed set
-/

@[expose] public section

universe u

namespace Algebra

variable {A : Type u} [CommRing A]

/-- The `A`-algebra `B` is étale over the complement of `V(I)` in `Spec A`. -/
def IsEtaleOverComplement (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] : Prop :=
  (PrimeSpectrum.zeroLocus (I.map (algebraMap A B) : Set B))ᶜ ⊆ etaleLocus A B

namespace IsEtaleOverComplement

end IsEtaleOverComplement

end Algebra
