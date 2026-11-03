/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Compact.KProjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/-!
# Remark 22.36.2 (09R1)

Finite graded projectivity is imposed after forgetting only the differential, so the graded
`A`-action is retained.  Together with the K-projective comparison condition, it gives a compact
object in the intrinsic derived category.
-/

/- Source-facing recall: finite generation of the underlying graded module is distinct from
compactness in the derived category; without the K-projective comparison condition, the latter is
not asserted here. -/
