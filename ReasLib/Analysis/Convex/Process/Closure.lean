/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process.Adjoint
public import ReasLib.Analysis.Convex.RecessionCone.Basic
import ReasLib.Analysis.Convex.PolarCone.Topology

/-!
# Closure and recession of convex processes

The closure of a convex process is taken on its graph. Taking the inverse
commutes with closure because swapping graph coordinates is a
homeomorphism. Every nonempty fiber of a closed convex process is closed
and has recession cone equal to the fiber at zero.

Taking a coordinate adjoint and then the opposite coordinate adjoint recovers
the graph closure by the bipolar theorem. For a closed process this recovers
the process itself.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

open scoped Pointwise


namespace ConvexProcess

/-- If `A` is closed, then its graph agrees with its own closure. -/
private lemma graph_eq_closure_of_isClosed {m n : ℕ}
    (A : ConvexProcess m n) (hA : A.IsClosed) :
    SetValuedOperator.graph A.toSetValued = closure (SetValuedOperator.graph A.toSetValued) := by
  -- Closedness gives `A.cl = A`, and then the closure-graph formula rewrites to a fixed-point
  -- identity for the graph of `A`.
  have hToSetValued : (A.cl).toSetValued = A.toSetValued := by
    exact congrArg ConvexProcess.toSetValued hA
  have hGraphRewrite :
      SetValuedOperator.graph (A.cl).toSetValued = SetValuedOperator.graph A.toSetValued := by
    exact congrArg SetValuedOperator.graph hToSetValued
  calc
    SetValuedOperator.graph A.toSetValued = SetValuedOperator.graph (A.cl).toSetValued := by
      exact hGraphRewrite.symm
    _ = closure (SetValuedOperator.graph A.toSetValued) :=
      graph_cl A

/-- Taking inverse swaps graph coordinates, and coordinate swap
commutes with topological closure. -/
private lemma inverseGraph_swap_and_closure {m n : ℕ}
    (A : ConvexProcess m n) :
    SetValuedOperator.graph A.inverseMap = Prod.swap '' SetValuedOperator.graph A.toSetValued ∧
      closure (Prod.swap '' SetValuedOperator.graph A.toSetValued) =
        Prod.swap '' closure (SetValuedOperator.graph A.toSetValued) := by
  constructor
  · exact SetValuedOperator.graph_inverse A.toSetValued
  · -- The coordinate-swap homeomorphism carries closures to closures of images.
    simpa [Prod.swap] using
      (Homeomorph.image_closure (Homeomorph.prodComm (Fin m → ℝ) (Fin n → ℝ))
        (SetValuedOperator.graph A.toSetValued)).symm

/-- If the process is closed, then its graph is closed and every
fiber is a closed set. -/
lemma isClosed_graph_and_fibers {m n : ℕ}
    (A : ConvexProcess m n) (hA : A.IsClosed) :
    _root_.IsClosed (SetValuedOperator.graph A.toSetValued) ∧ ∀ u, _root_.IsClosed (A.toSetValued u) := by
  have hclosureEq : SetValuedOperator.graph A.toSetValued = closure (SetValuedOperator.graph A.toSetValued) := by
    -- Closedness means `A.cl = A`, so the closure graph formula collapses to a fixed-point
    -- identity.
    exact graph_eq_closure_of_isClosed A hA
  have hGraphClosed : _root_.IsClosed (SetValuedOperator.graph A.toSetValued) := by
    -- A set equal to its closure is closed.
    rw [hclosureEq]
    exact isClosed_closure
  refine ⟨hGraphClosed, ?_⟩
  intro u
  have hEmbeddingContinuous : Continuous fun x : Fin n → ℝ => (u, x) := by
    -- The fiber over `u` is cut out by the continuous embedding `x ↦ (u, x)`.
    simpa using (Continuous.prodMk continuous_const continuous_id)
  have hpreimage :
      _root_.IsClosed ((fun x : Fin n → ℝ => (u, x)) ⁻¹' SetValuedOperator.graph A.toSetValued) :=
    hGraphClosed.preimage hEmbeddingContinuous
  have hfiber :
      (fun x : Fin n → ℝ => (u, x)) ⁻¹' SetValuedOperator.graph A.toSetValued = A.toSetValued u := by
    -- Unfold the graph definition to identify the preimage with the fiber.
    ext x
    simp [SetValuedOperator.graph]
  simpa [hfiber] using hpreimage

/-- The scaled iterate used in the limit argument can be rewritten
as a fixed vector plus a vanishing correction term. -/
private lemma scaledIterate_eq {n : ℕ} {x d : Fin n → ℝ} (k : ℕ) :
    ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x + (k : ℝ) • d) =
      d + ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x - d) := by
  -- Coordinatewise, this is the scalar identity
  -- `(k+1)⁻¹ (x_i + k d_i) = d_i + (k+1)⁻¹ (x_i - d_i)`.
  have hk : (((k : ℝ) + 1) : ℝ) ≠ 0 := by
    positivity
  ext i
  change (((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) * (x i + (k : ℝ) * d i)) =
    d i + ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) * (x i - d i)
  field_simp [hk]
  ring

/-- Every zero-fiber direction translates each fiber into itself,
hence belongs to every recession cone. -/
lemma zeroFiber_subset_rayRecessionCone {m n : ℕ}
    (A : ConvexProcess m n) (u : Fin m → ℝ) :
    A.toSetValued 0 ⊆ Set.rayRecessionCone ℝ (A.toSetValued u) := by
  have hStableDirections := A.zeroFiber_cone_and_stability.2
  intro d hd x hx t ht
  by_cases ht0 : t = 0
  · -- At `t = 0`, the recession-cone condition is tautological.
    simpa [ht0] using hx
  · have htNe : t ≠ 0 := ht0
    have hZeroNe : 0 ≠ t := by
      simpa [eq_comm] using htNe
    have htPos : 0 < t := by
      exact lt_of_le_of_ne ht hZeroNe
    have hScaledDirection : t • d ∈ A.toSetValued 0 :=
      ConvexProcess.smul_mem_zeroFiber A htPos hd
    rw [hStableDirections] at hScaledDirection
    have htMemSingleton : t • d ∈ ({t • d} : Set (Fin n → ℝ)) := by
      simp
    have hsum : x + t • d ∈ A.toSetValued u + ({t • d} : Set (Fin n → ℝ)) := by
      -- Put `x` and the translated zero-fiber direction into the Minkowski-sum description.
      exact Set.mem_add.2 ⟨x, hx, t • d, htMemSingleton, rfl⟩
    exact hScaledDirection u hsum

/-- For a closed convex process, every nonempty fiber has recession
cone equal to the zero fiber. -/
lemma rayRecessionCone_fiber_eq_zeroFiber {m n : ℕ}
    (A : ConvexProcess m n) (hA : A.IsClosed) :
    ∀ u, u ∈ A.dom → Set.rayRecessionCone ℝ (A.toSetValued u) = A.toSetValued 0 := by
  have hGraphClosed := (isClosed_graph_and_fibers A hA).1
  have hReciprocal :
      Filter.Tendsto (fun k : ℕ => ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ))
        Filter.atTop (nhds (0 : ℝ)) := by
    -- The reciprocal factor vanishes along the natural numbers.
    exact tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  intro u hu
  ext d
  constructor
  · intro hd
    change (A.toSetValued u).Nonempty at hu
    rcases hu with ⟨x, hx⟩
    have hIterates : ∀ k : ℕ, x + (k : ℝ) • d ∈ A.toSetValued u := by
      -- A recession direction keeps the fiber invariant under every nonnegative multiple.
      intro k
      have hkNonneg : 0 ≤ (k : ℝ) := by
        positivity
      exact hd hx (k : ℝ) hkNonneg
    have hGraphSequence :
        ∀ k : ℕ,
          ((((k : ℝ) + 1) : ℝ)⁻¹ • u,
            d + ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x - d)) ∈ SetValuedOperator.graph A.toSetValued := by
      intro k
      have hkPlusOnePos : 0 < (((k : ℝ) + 1) : ℝ) := by
        positivity
      have hkInvPos : 0 < ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) := by
        positivity
      have hScaled :
          ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x + (k : ℝ) • d) ∈
            A.toSetValued ((((k : ℝ) + 1) : ℝ)⁻¹ • u) := by
        have hmem :
            ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x + (k : ℝ) • d) ∈
              ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • A.toSetValued u := by
          -- Scale the fiber point `x + k d` into the dilated fiber.
          exact Set.mem_smul_set.2 ⟨x + (k : ℝ) • d, hIterates k, rfl⟩
        simpa [A.map_smul_pos u ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) hkInvPos] using hmem
      have hRewrite :=
        scaledIterate_eq (x := x) (d := d) k
      simpa [SetValuedOperator.graph, hRewrite] using hScaled
    have hFirstCoord :
        Filter.Tendsto (fun k : ℕ => ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • u)
          Filter.atTop (nhds (0 : Fin m → ℝ)) := by
      -- The scaling factor tends to `0`, so the first coordinates collapse to the origin.
      rw [tendsto_pi_nhds]
      intro i
      simpa using hReciprocal.mul tendsto_const_nhds
    have hSecondCoord :
        Filter.Tendsto
          (fun k : ℕ => d + ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x - d))
          Filter.atTop (nhds d) := by
      -- The correction term tends to `0`, so the second coordinates converge to `d`.
      rw [tendsto_pi_nhds]
      intro i
      have hMul :
          Filter.Tendsto
            (fun k : ℕ => ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) * (x i - d i))
            Filter.atTop (nhds (0 * (x i - d i))) := by
        simpa using hReciprocal.mul tendsto_const_nhds
      simpa using Filter.Tendsto.const_add (d i) hMul
    have hPairTendsto :
        Filter.Tendsto
          (fun k : ℕ =>
            ((((k : ℝ) + 1) : ℝ)⁻¹ • u,
              d + ((((k : ℝ) + 1) : ℝ)⁻¹ : ℝ) • (x - d)))
          Filter.atTop (nhds ((0 : Fin m → ℝ), d)) := by
      -- Combine the coordinate limits into a limit in the graph ambient space.
      simpa using Filter.Tendsto.prodMk_nhds hFirstCoord hSecondCoord
    have hLimitPoint : ((0 : Fin m → ℝ), d) ∈ SetValuedOperator.graph A.toSetValued := by
      -- Closedness of the graph forces the limit point to remain on the graph.
      exact IsClosed.mem_of_tendsto hGraphClosed hPairTendsto
        (Filter.Eventually.of_forall hGraphSequence)
    simpa [SetValuedOperator.graph] using hLimitPoint
  · -- The opposite inclusion is the translation-invariance characterization of the zero fiber.
    intro hd0
    exact zeroFiber_subset_rayRecessionCone A u hd0

/-- For any convex process `A`, `cl (A⁻¹) = (cl A)⁻¹`. If `A` is closed, then
each value set `A u` (for `u ∈ dom A`) is closed, and all such sets have the same recession cone,
namely `A 0`. -/
theorem cl_inverse_and_closed_fibers {m n : ℕ} (A : ConvexProcess m n) :
    (A.inverse.cl).toSetValued = ((A.cl).inverse).toSetValued ∧
      (A.IsClosed →
        (∀ u, u ∈ A.dom → _root_.IsClosed (A.toSetValued u)) ∧
          (∀ u, u ∈ A.dom → Set.rayRecessionCone ℝ (A.toSetValued u) = A.toSetValued 0)) :=
  by
  constructor
  · have hSwapA := inverseGraph_swap_and_closure A
    have hSwapAcl := inverseGraph_swap_and_closure (A.cl)
    have hGraphEq :
        SetValuedOperator.graph (A.inverse.cl).toSetValued =
          SetValuedOperator.graph ((A.cl).inverse).toSetValued := by
      -- Move both sides to graph level, where inverse becomes coordinate swap and closure commutes
      -- with that swap.
      calc
        SetValuedOperator.graph (A.inverse.cl).toSetValued
            = closure (SetValuedOperator.graph (A.inverse).toSetValued) :=
              graph_cl (A.inverse)
        _ = closure (Prod.swap '' SetValuedOperator.graph A.toSetValued) := by
          rw [inverse_toSetValued A, hSwapA.1]
        _ = Prod.swap '' closure (SetValuedOperator.graph A.toSetValued) := hSwapA.2
        _ = Prod.swap '' SetValuedOperator.graph (A.cl).toSetValued := by
          rw [graph_cl A]
        _ = SetValuedOperator.graph (A.cl).inverseMap := by
          rw [hSwapAcl.1]
        _ = SetValuedOperator.graph ((A.cl).inverse).toSetValued := by
          rw [inverse_toSetValued (A.cl)]
    exact toSetValued_eq_of_graph_eq hGraphEq
  · intro hA
    constructor
    · intro u hu
      -- Closedness of the graph gives closedness of each fiber by a continuous preimage argument.
      exact (isClosed_graph_and_fibers A hA).2 u
    · -- The recession cone computation is packaged in the dedicated helper lemma.
      exact rayRecessionCone_fiber_eq_zeroFiber A hA

private def adjointGraphDual {m n : ℕ} (o : ConvexSetOrientation)
    (q : Fin n → ℝ) (p : Fin m → ℝ) :
    Module.Dual ℝ ((Fin m → ℝ) × (Fin n → ℝ)) :=
  let φ := (dotProductEquiv ℝ (Fin n) q).comp (LinearMap.snd ℝ _ _) -
    (dotProductEquiv ℝ (Fin m) p).comp (LinearMap.fst ℝ _ _)
  match o with
  | .supremum => φ
  | .infimum => -φ

private theorem adjointGraphDual_apply {m n : ℕ} (o : ConvexSetOrientation)
    (q : Fin n → ℝ) (p : Fin m → ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    adjointGraphDual o q p (u, x) =
      match o with
      | .supremum => dotProduct x q - dotProduct u p
      | .infimum => dotProduct u p - dotProduct x q := by
  cases o <;> simp [adjointGraphDual, dotProductEquiv_apply_apply, dotProduct_comm, neg_sub]

private theorem exists_adjointGraphDual {m n : ℕ} (o : ConvexSetOrientation)
    (φ : Module.Dual ℝ ((Fin m → ℝ) × (Fin n → ℝ))) :
    ∃ q p, adjointGraphDual o q p = φ := by
  let q := φ.comp (LinearMap.inr ℝ (Fin m → ℝ) (Fin n → ℝ))
  let p := φ.comp (LinearMap.inl ℝ (Fin m → ℝ) (Fin n → ℝ))
  have h (u : Fin m → ℝ) (x : Fin n → ℝ) : p u + q x = φ (u, x) := by
    change φ (u, 0) + φ (0, x) = φ (u, x)
    rw [← map_add]
    simp
  cases o
  · refine ⟨(dotProductEquiv ℝ (Fin n)).symm q, (dotProductEquiv ℝ (Fin m)).symm (-p), ?_⟩
    apply LinearMap.ext
    rintro ⟨u, x⟩
    simpa [adjointGraphDual, add_comm] using h u x
  · refine ⟨(dotProductEquiv ℝ (Fin n)).symm (-q), (dotProductEquiv ℝ (Fin m)).symm p, ?_⟩
    apply LinearMap.ext
    rintro ⟨u, x⟩
    simpa [adjointGraphDual] using h u x

private theorem mem_adjointCoordOriented_iff_graphDual {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (q : Fin n → ℝ) (p : Fin m → ℝ) :
    p ∈ (adjointCoordOriented o A).toSetValued q ↔
      ∀ z ∈ SetValuedOperator.graph A.toSetValued, adjointGraphDual o q p z ≤ 0 := by
  rw [mem_adjointCoordOriented_iff]
  constructor
  · rintro h ⟨u, x⟩ hx
    have h' := h u x hx
    cases o <;> simpa only [adjointGraphDual_apply, sub_nonpos] using h'
  · intro h u x hx
    have h' := h (u, x) hx
    cases o <;> simpa only [adjointGraphDual_apply, sub_nonpos] using h'

/-- Applying the opposite coordinate adjoint to a bundled adjoint gives the
graph closure of the original convex process. -/
theorem adjointCoordProcess_opposite_adjoint_eq_cl {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) :
    (adjointCoordOriented o.opposite (adjointCoordProcess o A)).toSetValued = A.cl.toSetValued := by
  have hne : (A.graphCone : Set ((Fin m → ℝ) × (Fin n → ℝ))).Nonempty := by
    rw [coe_graphCone]
    exact ⟨(0, 0), A.zero_mem⟩
  have hb := polarCone_polar_eq_closure A.graphCone hne
  rw [coe_graphCone, ← graph_cl] at hb
  funext u
  ext x
  change _ ↔ (u, x) ∈ SetValuedOperator.graph A.cl.toSetValued
  have hGraph :
      (u, x) ∈ SetValuedOperator.graph A.cl.toSetValued ↔
        ∀ φ : Module.Dual ℝ ((Fin m → ℝ) × (Fin n → ℝ)),
          (∀ y ∈ SetValuedOperator.graph A.toSetValued, φ y ≤ 0) → φ (u, x) ≤ 0 := by
    rw [← hb]
    exact mem_polarCone_polar_iff _ _
  rw [hGraph, mem_adjointCoordOriented_iff]
  constructor
  · intro h φ hφ
    obtain ⟨q, p, rfl⟩ := exists_adjointGraphDual o φ
    have hm := (mem_adjointCoordOriented_iff_graphDual o A q p).2 hφ
    have h' := h q p hm
    cases o <;> simpa only [adjointGraphDual_apply, sub_nonpos, dotProduct_comm,
      ConvexSetOrientation.opposite] using h'
  · intro h q p hp
    have h' := h (adjointGraphDual o q p)
      ((mem_adjointCoordOriented_iff_graphDual o A q p).1 hp)
    cases o <;> simpa only [adjointGraphDual_apply, sub_nonpos, dotProduct_comm,
      ConvexSetOrientation.opposite] using h'

/-- The opposite coordinate adjoint recovers a closed process from its bundled adjoint. -/
theorem adjointCoordProcess_opposite_adjoint_eq_self {m n : ℕ} (o : ConvexSetOrientation)
    (A : ConvexProcess m n) (hA : A.IsClosed) :
    (adjointCoordOriented o.opposite (adjointCoordProcess o A)).toSetValued = A.toSetValued :=
  (adjointCoordProcess_opposite_adjoint_eq_cl o A).trans (congrArg ConvexProcess.toSetValued hA)

end ConvexProcess
