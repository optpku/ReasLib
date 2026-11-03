/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.DegenerateDecomposition.Comparison
public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace.Decomposition
import StacksCheckRecall

@[expose] public section

/-!
# Source-facing bridge for Lemma 14.23.6

@stack 019A

The normalized-plus-degenerate decomposition and its naturality API are owned by ReasLib.
-/

open CategoryTheory AlgebraicTopology
open scoped DoldKan

universe v u

namespace AlgebraicTopology.DoldKan

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (U : SimplicialObject A)

/- Lemma 14.23.6 (1): the source-signed normalized Moore inclusion is canonically split. -/

/- The source-signed owner exposes the component data and its natural form. -/

/- The degenerate retract exposes the complementary source summand. -/

/- Lemma 14.23.6 (2): the source alternating-face complex is the biproduct of its source-signed
normalized and degenerate summands. -/

/- Lemma 14.23.6 (3): the source-signed decomposition is functorial. -/

/- The Mathlib d₀ and `QInfty` decompositions remain available as convention-specific companions. -/
#check (normalizedMooreComplex.inclusion.appSplitMono U :
  SplitMono (inclusionOfMooreComplexMap U))

#check (AlgebraicTopology.DoldKan.QInfty.image U)
#check (AlgebraicTopology.DoldKan.QInfty.toImage U)
#check (AlgebraicTopology.DoldKan.QInfty.fromImage U)

variable (n : ℕ)
#check AlgebraicTopology.DoldKan.QInfty.evalImageIso U n
#check AlgebraicTopology.DoldKan.QInfty.degreeIso U n
#check AlgebraicTopology.DoldKan.QInfty.degreeProjection U n

/- The degreewise `D[U]` presentation remains available as the source-facing comparison. -/

/- The d₀-oriented natural decompositions are companion APIs. -/

end AlgebraicTopology.DoldKan
