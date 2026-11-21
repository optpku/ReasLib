module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

public section

namespace Submodule

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, a vector lies in the orthogonal complement of the
linear span of a set if and only if its inner product with every generator vanishes. -/
theorem mem_orthogonal_span_iff {C : Set H} {u : H} :
    u ∈ (Submodule.span ℝ C)ᗮ ↔ ∀ x ∈ C, inner ℝ x u = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hu x hx
    exact hu x (Submodule.subset_span hx)
  · intro hu x hx
    refine Submodule.span_induction
      (fun x hx ↦ hu x hx)
      (by simp)
      (fun x y _ _ hx hy ↦ by simp [inner_add_left, hx, hy])
      (fun a x _ hx ↦ by simp [inner_smul_left, hx])
      hx

end Submodule

namespace ClosedSubmodule

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- In a complete real inner product space, every vector is the sum of a unique ordered pair
of vectors from a closed submodule and its orthogonal complement, respectively. -/
theorem existsUnique_add_orthogonal (W : ClosedSubmodule ℝ V) (x : V) :
    ∃! yz : W × Wᗮ, (yz.1 : V) + (yz.2 : V) = x := by
  exact Submodule.existsUnique_add_of_isCompl_prod W.toSubmodule.isCompl_orthogonal x

end ClosedSubmodule
