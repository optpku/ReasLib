module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

public section

open scoped InnerProduct InnerProductSpace

universe u v

namespace ContinuousLinearMap

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The operator norm is the square root of the norm of the Gram operator `T†T`. -/
theorem norm_eq_sqrt_norm_adjoint_comp_self (T : H →L[ℝ] K) :
    ‖T‖ = Real.sqrt ‖T† ∘L T‖ := by
  calc
    ‖T‖ = Real.sqrt (‖T‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt ‖T† ∘L T‖ := by rw [sq, T.norm_adjoint_comp_self]

/-- The closures of the ranges of `TT†` and `T` coincide. -/
theorem topologicalClosure_range_self_comp_adjoint (T : H →L[ℝ] K) :
    (T ∘L T†).range.topologicalClosure = T.range.topologicalClosure := by
  calc
    (T ∘L T†).range.topologicalClosure = ((T ∘L T†).rangeᗮ)ᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
    _ = ((T ∘L T†)†.ker)ᗮ := by rw [(T ∘L T†).orthogonal_range]
    _ = ((T ∘L T†).ker)ᗮ := by rw [adjoint_comp, adjoint_adjoint]
    _ = (T†.ker)ᗮ := by rw [T.ker_self_comp_adjoint]
    _ = T.range.topologicalClosure := by
      rw [T†.orthogonal_ker, adjoint_adjoint]

/-- In the Hilbert direct sum `H ⊕ K`, the orthogonal complement of the graph of `T`
is the kernel of the canonical graph map `fst + T† ∘ snd`. -/
theorem orthogonal_hilbertGraph (T : H →L[ℝ] K) :
    (T.toLinearMap.graph.map (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap)ᗮ =
      (WithLp.fstL 2 ℝ H K + T† ∘L WithLp.sndL 2 ℝ H K).ker := by
  ext z
  constructor
  · intro hz
    change (WithLp.fstL 2 ℝ H K + T† ∘L WithLp.sndL 2 ℝ H K) z = 0
    apply ext_inner_right ℝ
    intro x
    have hz' := (Submodule.mem_orthogonal' _ _).mp hz (WithLp.toLp 2 (x, T x))
    have hgraph : WithLp.toLp 2 (x, T x) ∈
        T.toLinearMap.graph.map (WithLp.linearEquiv 2 ℝ (H × K)).symm.toLinearMap := by
      refine Submodule.mem_map.2 ?_
      exact ⟨(x, T x), by simp, rfl⟩
    simpa only [add_apply, comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, inner_add_left,
      T.adjoint_inner_left, inner_zero_left, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd] using hz' hgraph
  · intro hz
    change (WithLp.fstL 2 ℝ H K + T† ∘L WithLp.sndL 2 ℝ H K) z = 0 at hz
    rw [Submodule.mem_orthogonal']
    intro w' hw'
    rcases Submodule.mem_map.1 hw' with ⟨w, hw, rfl⟩
    rw [LinearMap.mem_graph_iff] at hw
    rcases w with ⟨x, y⟩
    have hy : y = T x := by simpa using hw
    subst y
    change ⟪z, WithLp.toLp 2 (x, T x)⟫_ℝ = 0
    have hz0 := congrArg (fun v : H ↦ ⟪v, x⟫_ℝ) hz
    simpa only [add_apply, comp_apply, WithLp.fstL_apply, WithLp.sndL_apply, inner_add_left,
      T.adjoint_inner_left, inner_zero_left, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.toLp_fst, WithLp.toLp_snd] using hz0

end ContinuousLinearMap
