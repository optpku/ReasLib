/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Tate.Tor.DividedPowers
import StacksCheckRecall

@[expose] public section

universe u

section Canonicality

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]

/-!
# Divided powers on the Tor algebra

Lemma 23.6.12 identifies `Tor_*^R(S, T)` as a canonical strictly graded-commutative algebra with
divided powers. The reusable owner constructs this structure from explicit Tate and base-change
models, identifies its carrier, unit, multiplication, and divided powers, and gives a universal
canonicality specification with existence and uniqueness.

The construction arguments stay explicit: no public algebra is selected from proof-level model
existence. Downstream mathematics can either use an explicit model or reason through the unique
`TateResolution.Tor.IsCanonical` specification.
-/

/- Lemma 23.6.12 (Tag 09PQ): the canonical Mathlib Tor modules carry a unique
strictly graded-commutative divided-power algebra arising from Tate/base-change models. -/

end Canonicality

