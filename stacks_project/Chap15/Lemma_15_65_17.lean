/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Noetherian
import StacksCheckRecall

/-!
# Lemma 15.65.17

@stack 066E

Over a Noetherian ring, pseudo-coherence is characterized by bounded-above finite homology; for
modules it is equivalent to finite generation.
-/

open CategoryTheory
open DerivedCategory.TStructure

universe u v

