/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Picard.Depth
public import ReasLib.RingTheory.Depth.RegularQuotient
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped ENat

universe u

/- Remark 52.26.3: for a Noetherian local ring which is a quotient of a regular
ring, a regular element in the maximal ideal, the stated prime-local depth
condition, and quotient depth at least three, restriction from the punctured
spectrum to the punctured closed fiber is injective on Picard groups. -/

section

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  (f : A) (hf_mem : f ∈ IsLocalRing.maximalIdeal A) (hf_regular : IsRegular f)

/- The quotient-depth bound is equivalent to depth at least four for the original
local ring under the same regular-element hypotheses. -/

end
