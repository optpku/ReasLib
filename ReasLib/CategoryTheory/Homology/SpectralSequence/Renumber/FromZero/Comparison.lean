/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.Renumber.FromZero
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage.OfZero.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison maps under standard renumbering from page zero

The composite comparison API transports entrywise isomorphisms through the page-one view and the
affine page-and-bidegree renumbering in one step.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.CohomologicalSpectralSequence.Renumber.FromZero

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.CohomologicalSpectralSequence.Renumber.FromZero
