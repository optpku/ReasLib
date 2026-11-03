/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Coherent
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Coherent.Module

import StacksCheckRecall

@[expose] public section

/-!
# Coherent-ring criteria for pseudo-coherence

@stack 0EWZ

Lemma 15.65.18 is recalled through the atomic coherent-tail, finite-presentation-tail, and
module-level owners in `PseudoCoherent.Coherent`; the textbook `TFAE` packaging is intentionally
not duplicated as a chapter-owned list.
-/

open CategoryTheory

universe u v

/- The module bridge is proof infrastructure for the source equivalences, not a numbered source
clause. -/

