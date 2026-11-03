/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.StandardEtale
public import ReasLib.RingTheory.Polynomial.Splitting
import StacksCheckRecall

/-!
# Finite faithfully flat étale neighborhoods

@stack 00UF

The standard-étale presentation, polynomial root lifting, and residue-field calculations in the
source proof are implementation details.  The stable chapter surface is the finite,
finitely-presented, faithfully-flat extension together with its prime-local factorization data.
-/

@[expose] public section

universe u v

namespace Algebra

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [IsStandardEtale R S]

end

end Algebra

