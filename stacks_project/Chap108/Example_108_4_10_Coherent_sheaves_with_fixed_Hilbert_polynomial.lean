/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Hilbert

/-!
# Example 108.4.10 (Coherent sheaves with fixed Hilbert polynomial)

Integer-valued rational Hilbert polynomials define open-and-closed algebraic
substacks. Their natural, disjoint clopen point loci cover every test scheme.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.CohStack
open CategoryTheory.MonoidalCategory
open scoped Bicategory

universe u

/- Example 108.4.10 (Coherent sheaves with fixed Hilbert polynomial): membership is equality at every integer and every point. -/

/- The Hilbert inclusion is an open immersion. -/

section

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
  [FinitePresentation f] [Separated f]  
  (P : ℤ → ℤ)

/- The Hilbert inclusion is a closed immersion. -/

/- The Hilbert substack is algebraic. -/

end

/- Each point has a unique polynomial agreeing at all integers. -/

/- Whole-family uniqueness holds when the test scheme has a point. -/

/- A connected test scheme has a global Hilbert polynomial. -/

/- Whole-space loci characterize substack membership. -/

/- The point loci are open and closed. -/

/- The point loci are natural under coherent-family morphisms. -/

/- Distinct polynomial loci are disjoint. -/

/- The polynomial loci cover every test scheme. -/

