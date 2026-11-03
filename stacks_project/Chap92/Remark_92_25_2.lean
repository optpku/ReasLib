/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.DerivedEvaluation
import StacksCheckRecall

/-!
# Computing derived projection lower shriek by the standard polynomial resolution

Evaluation on the functorial standard affine resolution computes fibre homology.
Its sheafification in nonpositive degrees represents derived projection lower shriek.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits AlgebraicTopology
open HomologicalComplex FiberedCategoryOver.FiberHomology Functor.LeftDerived
open scoped AlgebraicGeometry Simplicial

universe u w qS qT

namespace AlgebraicGeometry.Scheme.CotangentSite

/- Remark 92.25.2: the sheafified standard-resolution evaluation complex computes
 the actual total left derived functor of projection lower shriek. -/

end AlgebraicGeometry.Scheme.CotangentSite
