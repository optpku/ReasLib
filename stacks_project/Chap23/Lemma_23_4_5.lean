/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.AdicCompletion
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

section Surjective

variable {R : Type u} [CommRing R]
variable (J I : Ideal R) (n : ℕ) (h : J ^ n ≤ I)

/- Lemma 23.4.5 (tag `07KD`) (1): principal-adic completion surjects onto the quotient. -/

end Surjective

section Kernel

variable {R : Type u} [CommRing R]
variable (r : R) (I : Ideal R) (n : ℕ) (h : Ideal.span {r} ^ n ≤ I)
variable {x : AdicCompletion (Ideal.span {r}) R}

/- Lemma 23.4.5 (tag `07KD`) (2): the kernel is the image of the completion of `I`. -/

end Kernel

section Continuity

variable {R : Type u} [CommRing R] {I : Ideal R}
variable (gamma : DividedPowers I) (r : R) (n e : ℕ)
variable {x y : R} (hx : x ∈ I) (hy : y ∈ I)
variable (hxy : x - y ∈ Ideal.span {r} ^ e * I)

/- Lemma 23.4.5 (tag `07KD`) (3): divided powers are principal-adically continuous. -/

end Continuity

section UniqueExtension

variable {R : Type u} [CommRing R] {I : Ideal R}
variable (gamma : DividedPowers I) (r : R) (n : ℕ)
variable (h : Ideal.span {r} ^ n ≤ I)

/- Lemma 23.4.5 (tag `07KD`) (3): the compatible divided powers on the completion exist
uniquely. -/

end UniqueExtension

section EventualStability

variable {R : Type u} [CommRing R]
variable {I : Ideal R}
variable (gamma : DividedPowers I) (p : ℕ) [Fact p.Prime]
variable [Algebra (Int.LocalizationAtPrime p) R]
variable (n : ℕ) (h : Ideal.span {(p : R)} ^ n ≤ I)

/- Lemma 23.4.5 (tag `07KD`), moreover: high `p`-powers are eventually stable. -/

end EventualStability

section Limit

variable {R : Type u} [CommRing R] {I : Ideal R}
variable (gamma : DividedPowers I) (J : Ideal R) (offset : ℕ)
variable (hstable : gamma.IsStableUnderPowers J offset)
variable (hpow : J ^ offset ≤ I)
variable (gammaHat : DividedPowers
  (RingHom.ker (AdicCompletion.toQuotient J I offset hpow)))
variable (hgammaHat : gamma.IsDPMorphism gammaHat
  (algebraMap R (AdicCompletion J R)))

/- Lemma 23.4.5 (tag `07KD`), moreover: the `p`-adic completion is the limit of the stable
quotient tower in divided power rings. -/

end Limit

#check @AdicCompletion.toQuotient

#check @DividedPowers.IsStableUnderPowers

