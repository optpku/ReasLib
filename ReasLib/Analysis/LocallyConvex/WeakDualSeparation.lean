module

public import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Uniform

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weak-* closed convex subset of `WeakDual ℝ E` is
exactly the intersection of the evaluation halfspaces that contain it. -/
lemma WeakDual.mem_closedConvex_iff_eval
    {S : Set (WeakDual ℝ E)} {ξ : (WeakDual ℝ E)}
    (h_conv : Convex ℝ S) (h_closed : IsClosed S) :
    ξ ∈ S ↔ ∀ d : E, ∃ η ∈ S, ξ d ≤ η d := by
  constructor
  · intro hξ d
    -- Membership is witnessed by the same point of the closed convex set.
    exact ⟨ξ, hξ, le_rfl⟩
  · intro h_eval
    -- Every continuous linear functional on the weak dual is evaluation at some vector `d`.
    rw [← @iInter_halfSpaces_eq (E := WeakDual ℝ E) (s := S) _ _ _
      (WeakDual.instIsTopologicalAddGroup (𝕜 := ℝ) (E := E))
      (WeakDual.instContinuousSMul (𝕜 := ℝ) (E := E) ℝ)
      (WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)) h_conv h_closed]
    rw [Set.mem_iInter]
    intro l
    obtain ⟨d, rfl⟩ :=
      LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) l
    obtain ⟨η, hηS, hle⟩ := h_eval d
    refine ⟨η, hηS, ?_⟩
    change ξ d ≤ η d
    exact hle
