/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameBoundary
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Conj

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
open AlgebraicGeometry.Scheme CategoryTheory.PreGaloisCategory
noncomputable section
universe u

namespace MultiplicativeGroupTame
variable (k : Type u) [Field k]

def constantPoint (η : GeometricPoint (space k)) : GeometricPoint (Spec (.of k)) :=
  η.map (structureMap k)

end MultiplicativeGroupTame
