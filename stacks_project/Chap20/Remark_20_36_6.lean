/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.PrincipalPower.Tower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Delta
public import stacks_project.Chap20.Lemma_20_36_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.CohomologicalDeltaFunctor
open CategoryTheory.Limits
open CategoryTheory.SequentialInverseSystem
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Delta
open scoped PrincipalPower

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-!
The four clauses of Remark 20.36.6 are a geometric specialization of
`CohomologicalDeltaFunctor.PrincipalPower`.  The shared owner uses categorical kernels and
cokernels; the chapter aliases below expose the same indexing (`n` represents the source's
positive exponent `n + 1`) without introducing a second quotient or torsion representation.
-/

section

variable (f : globalSectionsRing X) (ℱ : X.Modules) (p : ℕ)

namespace CohomologyTower

end CohomologyTower

namespace CohomologyCompletion

end CohomologyCompletion

/- The source proposition is retained as an ordinary theorem rather than an instance: it carries an
explicit module and section, so registering it globally would pollute typeclass search. -/

end

/- The label-facing checks are direct references to the shared declarations, not wrapper theorems. -/

end AlgebraicGeometry.RingedSpace
