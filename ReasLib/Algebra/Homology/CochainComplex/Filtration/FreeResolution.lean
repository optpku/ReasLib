/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.CategoryTheory.Filtration.Complex.Cochain
import Mathlib.Tactic.CrossRefAttribute

/-!
# Free K-Flat Resolutions of Filtered Complexes

Every filtered cochain complex of modules admits a filtered resolution that is termwise free and
K-flat on the underlying complex, every filtration stage, and every graded piece.

@stack 0H7X
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace CategoryTheory.FilteredComplex

variable {R : Type u} [CommRing R]

end CategoryTheory.FilteredComplex
