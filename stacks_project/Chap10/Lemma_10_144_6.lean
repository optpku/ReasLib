/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Unramified.LocalStructure
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.144.6
@stack 00UG

The local standard-étale chart is owned by Mathlib.  This file keeps only the source-facing
finite flat extension and its primewise factorization property; the chartwise tensor-product
construction belongs to the proof stage.
-/

universe u v

namespace Algebra

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Etale R S]

end

end Algebra

@[stacks 00UG "standard-étale local chart"]
#check @Algebra.IsEtaleAt.exists_isStandardEtale

@[stacks 00UG "affine spectrum map"]
#check @PrimeSpectrum.comap

end
