/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime

@[expose] public section

/-!
# Relative scalar actions on completed prime local rings

For an algebra map `R → S` and a prime `q` of `S`, this leaf owns the
explicit algebra action of the completed local ring at `q.under R` on the
completed local ring at `q`.  It is not a global instance because it depends
on the chosen prime-local map.
-/

open IsLocalRing

universe u v

namespace AdicCompletion.AtPrime.Relative

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

end AdicCompletion.AtPrime.Relative
