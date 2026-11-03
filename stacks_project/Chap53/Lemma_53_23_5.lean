/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.DualizingSemiampleness
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
open AlgebraicGeometry.Scheme
open Scheme.DerivedQCoh.ProperDualizingComplex

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.23.5 (1): a proper one-dimensional at-worst-nodal scheme over a field,
with only constant global functions and no rational tail, is an irreducible plane conic
when its genus is zero. -/

/- Lemma 53.23.5 (2): under the same hypotheses in genus zero, the inverse tensor
power of the dualizing module is relatively very ample over the ground field. -/

/- Lemma 53.23.5 (3): under the same hypotheses in genus one, the dualizing module
is isomorphic to the structure module. -/

/- Lemma 53.23.5 (4): under the same hypotheses in genus at least two, every
integral tensor power of the dualizing module of exponent at least two is globally generated. -/

end AlgebraicGeometry.SchemeOverField
