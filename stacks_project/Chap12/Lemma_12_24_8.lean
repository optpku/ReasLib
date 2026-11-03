/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (E : CohomologicalSpectralSequence C 0)
variable (hBelow : E.IsBoundedBelow) (hAbove : E.IsBoundedAbove)
variable (hBounded : E.IsBounded)

/- Lemma 12.24.8 (1) [0BDV]: regularity is eventual stabilization of cycle pieces. -/

/- Lemma 12.24.8 (2) [0BDV]: coregularity is eventual stabilization of boundary pieces. -/

/- Lemma 12.24.8 (3) [0BDV]: boundedness is the conjunction of the two one-sided bounds. -/

/- Lemma 12.24.8 (4) [0BDV]: bounded below implies regular. -/

/- Lemma 12.24.8 (5) [0BDV]: bounded above implies coregular. -/

/- A bounded spectral sequence supplies both stabilization properties directly. -/

