/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.TorAmplitude
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open ModuleCat.UpperShriek

noncomputable section

universe u

/- Lemma 47.25.8 (1): for a flat finite-type map of Noetherian rings, localized
nonzero cohomology of the relative dualizing complex at `q` can occur only in
degrees `i ∈ Set.Icc (-(d : ℤ)) 0`, where `d` is the local dimension of the fibre
at `q`. -/

/- Lemma 47.25.8 (2): if every fibre of a flat finite-type map of Noetherian
rings has Krull dimension at most `d`, then its presentation-defined relative
dualizing complex has Tor amplitude in `[-d, 0]` over the base ring. -/

