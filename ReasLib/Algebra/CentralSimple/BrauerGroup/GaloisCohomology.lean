/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.BrauerGroup.DegreeClasses
public import ReasLib.Algebra.GroupCohomology.Nonabelian
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Central simple algebras and nonabelian Galois cohomology

This module re-exports central simple algebras of prescribed degree and their
isomorphism relation, along with Galois group actions and nonabelian `H¹`.
The cohomology exports include the quotient of continuous multiplicative
1-cocycles with discrete coefficients by the cohomology relation, and the
entrywise action of field automorphisms on projective general linear groups.
-/

@[expose] public section

universe u v

open scoped MatrixGroups

namespace CSA

end CSA

end
