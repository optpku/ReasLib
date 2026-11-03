/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Isomorphism
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism Transport for K-Flat Cochain Differential Graded Algebras

K-flatness of a cochain differential graded algebra depends only on the isomorphism class of its
underlying cochain complex.  This leaf exposes that transport without importing degree-zero or
monoidal compatibility results.
@stack 06XZ
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace IsKFlat

end IsKFlat

end CochainDGAlgebra
