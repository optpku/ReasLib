/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Relative.Algebraization
import StacksCheckRecall

/-!
# Proposed relative pseudo-coherent generalization of derived Grothendieck existence

Remark 77.13.7 proposes that algebraization should continue to hold when
`X ⟶ Spec A` is separated and of finite presentation, with each stage complex
relatively pseudo-coherent and supported on a closed subset proper over its stage
ring. The source leaves this generalization unproved.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

/- Remark 77.13.7 proposes the following relative pseudo-coherent proper-support
algebraization statement; it remains unproved. -/

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
