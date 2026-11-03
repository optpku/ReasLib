/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Reduction

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- Lemma 55.11.8 (1): In Situation 55.9.3, for a minimal model with multiplicity gcd one
and constant global functions on the reduced special fibre, the degree-one structure-sheaf
cohomology map from the special fibre to its reduction is surjective. -/

/- Lemma 55.11.8 (2): under the same hypotheses, if the special fibre is nonreduced, the
degree-one reduction cohomology map has a nontrivial kernel. -/

end AlgebraicGeometry.Scheme.Hom
