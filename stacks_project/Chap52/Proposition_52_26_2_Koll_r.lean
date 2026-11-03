/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.«52_25_1_1_EulerCharacteristic»
public import ReasLib.RingTheory.Depth.RegularQuotient
public import ReasLib.RingTheory.Depth.Dualizing
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Picard.Depth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped ENat

universe u

/- Proposition 52.26.2 (Kollár): Picard pullback from the punctured spectrum
to its regular principal closed fiber is injective under the dualizing and
depth hypotheses. -/

/- The final assertion derives the primewise depth condition from `(S₂)` and
dimension at least four. -/

section

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  (f : A) (hf_mem : f ∈ IsLocalRing.maximalIdeal A) (hf_regular : IsRegular f)

/- The equivalent quotient-depth formulation of the depth-three hypothesis. -/

end
