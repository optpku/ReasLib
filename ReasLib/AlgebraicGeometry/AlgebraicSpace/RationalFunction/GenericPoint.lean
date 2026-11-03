/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.GenericPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Basic

/-!
# Rational functions at generic points of integral algebraic spaces

Evaluation of dense-open representatives identifies the rational-function ring
with the residue field and the henselian local ring at a generic point. These
comparisons give a commuting triangle of canonical ring equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace GenericPointComparison

end GenericPointComparison

end AlgebraicGeometry.AlgebraicSpace
