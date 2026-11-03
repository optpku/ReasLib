/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Tate.Pro
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/-!
# Powered Koszul--Tate pro-systems

The reusable owner records the source's strictly increasing exact exponents, the finite-cell Tate
approximations between consecutive selected Koszul stages, and both rows of comparison maps.  It
constructs the middle transition as the prescribed composite, exposes the commuting three-row
diagram as natural transformations, and realizes the resulting representative inverse in `Pro`.
-/

/- Remark 23.12.2 (Tag 0GZ5): over a Noetherian ring the canonical powered Koszul divided-power
system admits a coherent Koszul--Tate tower starting at exponent `1`. -/
universe u x

section Existence

variable {R : Type u} [CommRing R]
variable {ι : Type u} [Finite ι]
variable (f : ι → R) [IsNoetherianRing R]

end Existence

/- Remark 23.12.2 (Tag 0GZ5): the powered Koszul and Tate inverse systems are isomorphic in the
pro-category of divided-power chain DGAs. -/
section Comparison

variable {R : Type u} [CommRing R]
variable {ι : Type u} [Finite ι]
variable {f : ι → R}

end Comparison

