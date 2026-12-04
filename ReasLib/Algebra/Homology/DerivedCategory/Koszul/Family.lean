/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.Algebra.Homology.Embedding.DownNat
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect

/-!
# Finite-family Koszul complexes in the derived category

This module reexports the linear form on a finite free module determined by a family of ring
elements, the input to the Koszul complex construction. It also exposes the monoidal embedding
that places chain degree `n` in cochain degree `-n` and the definition of perfect objects in the
derived category using bounded complexes of finite projective modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ComplexShape

universe u

namespace KoszulComplex

variable {R : Type u} [CommRing R]

end KoszulComplex
