/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.FrobeniusGraph.SumSquares
import StacksCheckRecall

#check (MvPolynomial.FrobeniusGraph.sumSquares :
  MvPolynomial MvPolynomial.FrobeniusGraph.Coord ℤ)
#check (MvPolynomial.FrobeniusGraph.sumSquaresFactorLeft :
  ∀ p : ℕ, MvPolynomial (Fin 2) (ZMod p))
#check (MvPolynomial.FrobeniusGraph.sumSquaresFactorRight :
  ∀ p : ℕ, MvPolynomial (Fin 2) (ZMod p))

/- Exercise 111.29.3 -/

