/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameBoundary
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Conj

/-!
# Geometric points over the base of the multiplicative group

For a field `k`, the multiplicative group is presented as the projective line
with zero and infinity removed. The definition `constantPoint` sends a geometric
point of this open subscheme to a geometric point of `Spec k` by composing with
the structure morphism.
-/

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
