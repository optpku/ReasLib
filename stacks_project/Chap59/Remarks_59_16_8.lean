/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.Acyclic
public import ReasLib.Algebra.Module.DescentDatum.FaithfullyFlat
import StacksCheckRecall

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B]

/- Remarks 59.16.8 (1): for a faithfully flat map A → B, the coefficient-free
extended Amitsur cochain complex is acyclic, giving
exactness of the associated Cech complex in positive degrees. -/

/- Remarks 59.16.8 (2): a descent datum along a faithfully flat algebra is
reconstructed from its degree-zero invariant module. -/

/- Remarks 59.16.8 (2): the corresponding base-ring module is the kernel of
the map n ↦ 1 ⊗ n − D.equiv (n ⊗ 1). -/

