/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.FrobeniusGraph

#check (MvPolynomial.FrobeniusGraph.Coord)
#check (MvPolynomial.FrobeniusGraph.specialize :
  ∀ p : ℕ, MvPolynomial MvPolynomial.FrobeniusGraph.Coord ℤ →+*
    MvPolynomial (Fin 2) (ZMod p))

