/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant.OneDimensional
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v

variable (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
variable [AddCommGroup M] [Module R M]

/- Lemma 42.68.5 (1): the determinant space of a finite-length module over a local ring
has dimension one over the residue field. -/

/- Lemma 42.68.5 (2): the symbol of any admissible sequence spanning a finite-length
module generates its determinant space over the residue field. -/

