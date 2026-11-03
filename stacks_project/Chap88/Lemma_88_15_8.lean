/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.AdicCompletion.RigFlat
import StacksCheckRecall

/-!
# Descent of rig-flatness along a faithfully flat square
-/

@[expose] public section

universe u

/- Lemma 88.15.8 In a commutative square of adic Noetherian topological rings
whose arrows are adic and topologically of finite type, flatness of A →+* A',
faithful flatness of B →+* B', and rig-flatness of A' →+* B' imply rig-flatness
of A →+* B. -/

