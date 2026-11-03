/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.Relative.Coordinate
import StacksCheckRecall

/-!
@stack 0520
-/

@[expose] public section

noncomputable section

open MvPolynomial
open RelativeDimensionAt

universe u v

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S]
variable (q : PrimeSpectrum S) (n : ℕ)
variable (hdim : relativeDimensionAt R S q = (n : WithBot ℕ∞))
variable (r : ℕ)
variable (htr : Ideal.ResidueField.trdegToNat (q.asIdeal.under R) q.asIdeal = r)

/- Lemma 10.125.3: let `R → S` be a finite-type ring map and `q : Spec(S)`.
If `relativeDimensionAt R S q = n` and the residue-field transcendence degree is `r`,
then after inverting elements outside the relevant primes there is a quasi-finite
polynomial chart whose contraction is the base prime together with the tail coordinate ideal. -/

/- The canonical-index convenience theorem removes `r` and `htr` when the target index is derived. -/

end
