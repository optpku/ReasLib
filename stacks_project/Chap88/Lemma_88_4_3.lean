/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.RigSmooth.FiniteType
import StacksCheckRecall

/-!
# Finite-type smoothness away from V(I) versus rig-smoothness of the completion

Lemma 88.4.3 compares smoothness of Spec B → Spec A over Spec A \ V(I)
with rig-smoothness of the I-adic completion B^∧.
-/

@[expose] public section

universe u

/- Lemma 88.4.3. Smoothness over Spec A \ V(I) implies rig-smoothness of
the completion, and the converse holds after localization at an element of 1 + IB. -/

