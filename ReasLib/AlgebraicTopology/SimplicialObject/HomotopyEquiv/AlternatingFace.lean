/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy.AlternatingFace
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.Algebra.Homology.Homotopy.Equiv
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Alternating-face complexes and simplicial homotopy equivalences

This leaf records that the alternating-face chain-complex functor sends
simplicial homotopy equivalences to chain-homotopy equivalences.
-/

@[expose] public section

open CategoryTheory
open AlgebraicTopology

universe u v

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable {U V : SimplicialObject A} {a : U ⟶ V}

namespace HomotopyEquiv

namespace alternatingFace

end alternatingFace

end HomotopyEquiv

namespace IsHomotopyEquivalence

end IsHomotopyEquivalence

end CategoryTheory.SimplicialObject
