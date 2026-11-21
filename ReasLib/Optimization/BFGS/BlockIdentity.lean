module

public import ReasLib.Optimization.QuasiNewton
public import ReasLib.LinearAlgebra.Matrix.BlockIdentity

public section

namespace BFGS

/-- A BFGS update by secant vectors in a subspace preserves invariance of that subspace
and identity action on its orthogonal complement. -/
theorem update_isBlockIdentityOn
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} {V : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hB : Matrix.IsBlockIdentityOn B V) {s y : EuclideanSpace ℝ ι}
    (hs : s ∈ V) (hy : y ∈ V) : Matrix.IsBlockIdentityOn (update B s y) V := by
  have hB_parts := Matrix.isBlockIdentityOn_iff B V |>.mp hB
  rw [Matrix.isBlockIdentityOn_iff]
  constructor
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro z hz
    rw [update_toLpLin_apply]
    exact V.add_mem
      (V.sub_mem (hB_parts.1 hz) (V.smul_mem _ (V.smul_mem _ (hB_parts.1 hs))))
      (V.smul_mem _ (V.smul_mem _ hy))
  · intro z hz
    have hBz : Matrix.toLpLin 2 2 B z = z := hB_parts.2 z hz
    have hzs : inner ℝ z s = 0 := Submodule.inner_left_of_mem_orthogonal hs hz
    have hzy : inner ℝ z y = 0 := Submodule.inner_left_of_mem_orthogonal hy hz
    rw [update_toLpLin_apply, hBz, hzs, hzy]
    simp only [zero_smul, smul_zero, sub_zero, add_zero]

end BFGS
