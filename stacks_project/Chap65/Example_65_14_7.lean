/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

/- Example 65.14.7 (1): the canonical Galois action on the spectrum of the complex
algebraic numbers over the rational spectrum is residue-field free and defines an
étale equivalence relation. -/

/- Example 65.14.7 (2): the fppf quotient is an algebraic space over the rational
spectrum, with its canonical representable étale locally-surjective atlas. -/
@[stacks 02Z6] #check (AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient.sheafOfPoints :
  Sheaf
    (Scheme.fppfTopology.over AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient.base)
    (Type 1))

/- Example 65.14.7 (3): the finite Galois subgroups are trivial or conjugate to the
order-two conjugation subgroup, which fixes the real algebraic numbers. -/

/- Example 65.14.7 (4): an algebraic extension of the rationals with a point of this
quotient is rationally isomorphic to the complex or real algebraic numbers. -/

