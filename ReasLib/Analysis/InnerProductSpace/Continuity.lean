module

public import Mathlib.Analysis.InnerProductSpace.Continuous

public section

namespace PreInnerProductSpace.Core

/-- A positive semidefinite inner product is jointly continuous for the product topology
induced on each factor by the seminorm `x ↦ √(RCLike.re (c.inner x x))`. -/
theorem continuous_inner {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (c : PreInnerProductSpace.Core 𝕜 V) :
    let g := @InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 V _ _ _ c
    let t := g.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    @Continuous (V × V) 𝕜 (@instTopologicalSpaceProd V V t t) _
      (fun p => c.inner p.1 p.2) :=
  @_root_.continuous_inner 𝕜 V _
    (@InnerProductSpace.Core.toSeminormedAddCommGroup 𝕜 V _ _ _ c) (InnerProductSpace.ofCore c)

end PreInnerProductSpace.Core
