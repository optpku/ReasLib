/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.Relative
public import stacks_project.Chap38.Lemma_38_43_14

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.ModuleDerived

open RingedSpace.ModuleDerived.Cohomology
open RingedSpace.IdealSheaf.Eta.Derived
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveLineModification

variable {X W : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)

/- Lemma 38.44.1 (1): the good-triple modification is an isomorphism over the union of
the relative projective line above the finite-free locus and the divisor complement. -/

/- Lemma 38.44.1 (2): on the inverse image of the divisor complement, the canonical
derived eta-pullback is isomorphic to the pullback of `E` from `X`. -/

/- Lemma 38.44.1 (3)-(4): one finitely presented closed subscheme above the finite-free
locus has finite locally free derived eta-cohomology and the prescribed stalk ranks. -/

/- Lemma 38.44.1 (5): a locally bounded termwise finite locally free representative of
`E` yields such a representative of the canonical derived eta-pullback on `W`. -/

end AlgebraicGeometry.Scheme.ProjectiveLineModification
