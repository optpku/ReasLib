/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.MappingConeComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

/- Lemma 22.9.2 (09KC): for an admissible DG-module short exact sequence, the triangle
`(M[-1], K, L, delta[-1], alpha, beta)` is isomorphic in the intrinsic DG homotopy category to
the cone triangle `(M[-1], K, C(delta[-1]), delta[-1], i, p)` of the explicitly deshifted
connecting map. -/

/- Once a graded splitting is supplied, the comparison is the explicit isomorphism whose third
component is the splitting identification `x ↦ (sigma.r x, S.g x)`. -/

/- The deshifted connecting map and triangles remain available as explicit data. -/

