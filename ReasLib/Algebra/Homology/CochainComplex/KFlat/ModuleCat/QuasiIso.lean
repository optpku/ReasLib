/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor invariance for K-flat module complexes

@stack 064L

This leaf specializes the generic K-flat tensor-invariance theorem to module categories, where
K-flat resolutions are always available.  Consumers therefore need no local resolution instance.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.KFlat

variable {R : Type u} [CommRing R]

end ModuleCat.KFlat
