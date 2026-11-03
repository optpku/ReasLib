/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Amitsur.CosimplicialModule
public import ReasLib.AlgebraicTopology.Cech.Conerve.SplitMono.Homotopy

/-!
# Homotopy contraction of a split Amitsur cosimplicial algebra

An algebra section determines split-monomorphism data for the structural map and hence a
homotopy equivalence from the constant cosimplicial algebra to its Amitsur construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace Algebra.Amitsur

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

end Algebra.Amitsur
