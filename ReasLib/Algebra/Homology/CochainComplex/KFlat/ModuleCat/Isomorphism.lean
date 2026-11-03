/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism Transport for K-Flat Complexes over a Ring

This file specializes relative isomorphism transport to the universe-polymorphic tensor
bifunctor defining K-flatness over a commutative ring.
@stack 06XZ
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace IsKFlatOver

end IsKFlatOver

end CochainComplex
