/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Exactness

/-!
# Adic completion of module short complexes

This leaf packages the objectwise `I`-adic completion of a short complex of
modules.  The finite Noetherian exactness criterion is separated from the
flat-cokernel criterion in `Exactness.ShortComplex.Flat`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AdicCompletion

variable {R : Type u} [CommRing R]

end AdicCompletion
