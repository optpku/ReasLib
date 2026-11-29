module

public import Mathlib.Topology.Algebra.ConstMulAction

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
