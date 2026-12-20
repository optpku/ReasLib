/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.EuclideanEpigraph

/-!
# Closure of the Euclidean epigraph

For an extended-real-valued function on a real coordinate space that never
takes negative infinity, the topological closure of its Euclidean epigraph
is the Euclidean epigraph of its convex-function closure. The result
transports the real-height product epigraph identity to Euclidean space
with the height as the last coordinate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 7.
-/

/-- For a function that never takes the value `⊥`, closing its Euclidean epigraph
gives the Euclidean epigraph of its convex-function closure. -/
public theorem closure_embedded_epigraph_eq_convexFunctionClosure {n : Nat}
    {f : (Fin n → ℝ) → EReal} (hbot : ∀ x, f x ≠ (⊥ : EReal)) :
    closure (euclideanEpigraph f) = euclideanEpigraph (convexFunctionClosure f) := by
  ext w
  obtain ⟨⟨y, z⟩, rfl⟩ := (appendAffineEquiv n 1).surjective w
  let x := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n) y
  let μ := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1) z 0
  have hy : (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm x = y :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).symm_apply_apply y
  have hz : (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).symm (fun _ => μ) = z := by
    apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 1)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [← hy, ← hz, mem_closure_euclideanEpigraph_iff, mem_euclidean_epigraph_iff,
    ← (epigraph_convexFunctionClosure_eq_closure_epigraph f hbot).1]
  exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ x, h⟩⟩
