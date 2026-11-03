/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Resolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through K-flat complexes

@stack 0G6M

A morphism whose source is K-flat factors up to homotopy through a quasi-isomorphism from a
K-flat complex.  If the source is also termwise flat, the intermediate complex can be chosen
termwise flat as well.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]
variable {K L : CochainComplex (ModuleCat R) ℤ}

end CochainComplex
