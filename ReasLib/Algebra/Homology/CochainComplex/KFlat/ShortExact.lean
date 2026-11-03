/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.ShortComplex.UniversallyExact.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complexes in short exact sequences

@stack 0BYH

For a short exact sequence of cochain complexes of modules whose right term is termwise flat,
K-flatness satisfies two-out-of-three.  The three implications are exposed separately so that
consumers can use exactly the pair of hypotheses available to them.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R]
variable {S : ShortComplex (CochainComplex (ModuleCat R) ℤ)}

end CategoryTheory.ShortComplex.ShortExact
