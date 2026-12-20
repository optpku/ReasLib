/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Restricting a group action to a subgroup

If a group acts on a topological space and each group element acts by a continuous
map, the restricted action of any subgroup has the same property. The
`Subgroup.continuousConstSMul` instance supplies this continuity for fixed
subgroup elements.
-/

public section

namespace Subgroup

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- If every translate of a group action is continuous, so is every translate of its
restriction to a subgroup. -/
instance continuousConstSMul (H : Subgroup G) [ContinuousConstSMul G X] :
    ContinuousConstSMul H X where
  continuous_const_smul h :=
    continuous_const_smul (h : G)

end Subgroup
