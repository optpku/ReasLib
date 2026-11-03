/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
public import ReasLib.Algebra.Homology.HomologicalComplex.HomologyMaps
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology annihilators from null-homotopies

This leaf owns the module-valued consequences of null-homotopic scalar endomorphisms.  It is
separate from degreewise map identities so downstream constructions can import the annihilator
API without inheriting a chapter-specific Koszul presentation.
@stack 0663
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace HomologicalComplex.Homology

variable {R : Type u} [CommRing R]
variable {ι : Type*} {c : ComplexShape ι}
variable {K : HomologicalComplex (ModuleCat R) c}

end HomologicalComplex.Homology

end
