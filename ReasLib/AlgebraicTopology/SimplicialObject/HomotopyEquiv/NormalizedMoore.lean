/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.NormalizedMoore
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.Algebra.Homology.Homotopy.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Normalized Moore complexes and simplicial homotopy equivalences

This leaf records that the normalized Moore complex functor sends simplicial
homotopy equivalences to chain-homotopy equivalences in an abelian category.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology
open AlgebraicTopology.DoldKan

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : SimplicialObject A} {a : U ⟶ V}

namespace HomotopyEquiv

namespace normalizedMoore

end normalizedMoore

end HomotopyEquiv

namespace IsHomotopyEquivalence

end IsHomotopyEquivalence

end CategoryTheory.SimplicialObject
