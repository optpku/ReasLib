/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Tate
import StacksCheckRecall

@[expose] public section

/-!
# Powered Koszul--Tate approximations

The reusable owner fixes the exact-power Koszul chain DGAs and their canonical transitions, equips
the whole system with explicit canonical compatible divided powers, and constructs the canonical
augmentation to `R ⧸ Ideal.powerSpan f n`. A finite approximation records a positive exponent
`N ≥ n`, a finite-positive-generator Tate resolution of the `N`th power quotient, comparison maps
`K_N ⟶ A ⟶ K_n`, the two canonical composite conditions, `A₀ = R`, a genuine quasi-isomorphic
augmentation, and the induced finite-power quotient map on zeroth homology.

The canonical Koszul divided powers are explicit standard-basis data in the reusable owner. Only
existence of a finite Tate approximation remains proposition-valued; no chapter declaration
chooses such an approximation by `Classical.choice`.
-/

/- Lemma 23.12.1 (Tag 0GZ4): over a Noetherian ring, every positive exact-power Koszul stage has
a finite divided-power Tate approximation from some later exact-power stage. -/
universe u x

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {ι : Type u} [Finite ι]
variable (f : ι → R) (n : ℕ+)

end

#check @KoszulComplex.PowerQuotient.presentation

#check @Ideal.powerSpan
#check @Ideal.powerQuotientMap

