/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct.EReal
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences

/-!
# Limiting vector subgradients of extended-real objectives

The limiting subdifferential is defined by closing the graph of Fréchet
subgradients with the objective value included as a coordinate. It
therefore admits a sequential characterization in which points,
objective values, and subgradients converge together.

The module proves closedness of the fibers and stability under limits
with convergent objective values. It also gives a finite-domain version
for `WithTop ℝ` objectives and studies criticality through membership of
the zero vector, including the local minimum rule and a uniform positive
lower bound on subgradient norms near a noncritical point and its value.
-/

open Filter
open scoped RealInnerProductSpace Topology

universe u

namespace Subdifferential

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The limiting subdifferential is given by the closure of the Fréchet graph
lifted with a function-value coordinate. -/
@[expose] public def limiting (σ : E → EReal) (x : E) : Set E :=
  {v | (x, σ x, v) ∈ closure {q : E × EReal × E | q.2.1 = σ q.1 ∧ q.2.2 ∈ frechet σ q.1}}

/-- Membership in the limiting subdifferential is characterized by convergent
points, function values, and Fréchet subgradients along the same sequence. -/
public theorem mem_limiting_iff {σ : E → EReal} {x v : E} :
    v ∈ limiting σ x ↔ ∃ points subgradients : ℕ → E,
      (∀ k, subgradients k ∈ frechet σ (points k)) ∧
      Tendsto points atTop (𝓝 x) ∧ Tendsto (σ ∘ points) atTop (𝓝 (σ x)) ∧
      Tendsto subgradients atTop (𝓝 v) := by
  -- First countability turns membership in the lifted graph closure into a sequence.
  change (x, σ x, v) ∈ closure
    {q : E × EReal × E | q.2.1 = σ q.1 ∧ q.2.2 ∈ frechet σ q.1} ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨triples, hGraph, hLimit⟩
    -- Project the common sequence; graph membership identifies its value coordinate.
    refine ⟨fun k ↦ (triples k).1, fun k ↦ (triples k).2.2,
      fun k ↦ (hGraph k).2, hLimit.fst_nhds, ?_, hLimit.snd_nhds.snd_nhds⟩
    exact hLimit.snd_nhds.fst_nhds.congr (fun k ↦ (hGraph k).1)
  · rintro ⟨points, subgradients, hFrechet, hPoints, hValues, hSubgradients⟩
    -- Pair the convergent coordinates to recover a sequence in the lifted graph.
    exact ⟨fun k ↦ (points k, σ (points k), subgradients k),
      fun k ↦ ⟨rfl, hFrechet k⟩, hPoints.prodMk_nhds (hValues.prodMk_nhds hSubgradients)⟩

/-- The critical set of `σ` consists of the points with zero as a limiting subgradient. -/
@[expose] public def criticalSet (σ : E → EReal) : Set E :=
  {x | 0 ∈ limiting σ x}

/-- A point is critical exactly when its limiting subdifferential contains zero. -/
public theorem mem_criticalSet_iff {σ : E → EReal} {x : E} :
    x ∈ criticalSet σ ↔ 0 ∈ limiting σ x := by
  -- Membership in the defining set is exactly the zero-subgradient condition.
  rfl

/-- The limiting subdifferential of a `WithTop ℝ` objective, taken to be empty at points
where the objective is `⊤`. -/
@[expose] public def limitingOnDomain (σ : E → WithTop ℝ) (x : E) : Set E :=
  {v ∈ limiting (WithBot.some ∘ σ) x | σ x < ⊤}

/-- Membership requires a finite objective value and membership in the limiting
subdifferential of the lifted objective. -/
public theorem mem_limitingOnDomain_iff {σ : E → WithTop ℝ} {x v : E} :
    v ∈ limitingOnDomain σ x ↔ σ x < ⊤ ∧ v ∈ limiting (WithBot.some ∘ σ) x := by
  -- Membership in the guarded set is the same conjunction in reverse order.
  exact and_comm

/-- At a finite objective value, the domain guard leaves the limiting subdifferential
of the lifted objective unchanged. -/
public theorem limitingOnDomain_eq_limiting {σ : E → WithTop ℝ} {x : E} (hFinite : σ x < ⊤) :
    limitingOnDomain σ x = limiting (WithBot.some ∘ σ) x := by
  -- At a finite value, the guard places no further restriction on membership.
  refine Set.ext fun v ↦ ?_
  rw [mem_limitingOnDomain_iff, and_iff_right hFinite]

/-- Outside the effective domain the limiting subdifferential is empty. -/
public theorem limitingOnDomain_eq_empty {σ : E → WithTop ℝ} {x : E} (hTop : σ x = ⊤) :
    limitingOnDomain σ x = ∅ := by
  -- At `⊤`, strict irreflexivity rules out every candidate subgradient.
  refine Set.ext fun v ↦ ?_
  rw [mem_limitingOnDomain_iff, hTop]
  simp only [lt_irrefl, false_and, Set.mem_empty_iff_false]

/-- If zero is outside the limiting subdifferential at `x`, the norms of limiting
subgradients are bounded below by a positive constant when both the point and
the objective value are near those at `x`. -/
public theorem exists_uniform_norm_bound_of_not_mem_limiting
    {g : E → EReal} {x : E} (h : 0 ∉ limiting g x) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 (g x), ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ U, g y ∈ V → ∀ v ∈ limiting g y, r ≤ ‖v‖ := by
  -- Take a product neighborhood in the complement of the closed lifted graph.
  let C := closure {q : E × EReal × E | q.2.1 = g q.1 ∧ q.2.2 ∈ frechet g q.1}
  have hout : (x, g x, 0) ∈ Cᶜ := h
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hout)
  obtain ⟨V, hV, B, hB, hVB⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨U, hU, V, hV, r, hr, fun y hy hyV v hv ↦ le_of_not_gt ?_⟩
  intro hvr
  have hvBall : v ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hvr
  have hvB : v ∈ B := hrB hvBall
  exact (hUW ⟨hy, hVB ⟨hyV, hvB⟩⟩ : (y, g y, v) ∈ Cᶜ) hv

/-- The lifted Fréchet graph consists of triples of a point, its objective value,
and a Fréchet subgradient at that point. -/
@[expose] public def frechetValueGraph (σ : E → EReal) : Set (E × EReal × E) :=
  {q | q.2.1 = σ q.1 ∧ q.2.2 ∈ frechet σ q.1}

/-- A slope is a limiting subgradient at `x` exactly when its triple with `x`
and `σ x` lies in the closure of the lifted Fréchet graph. -/
public theorem mem_limiting_iff_mem_valueGraph_closure {σ : E → EReal} {x v : E} :
    v ∈ limiting σ x ↔ (x, σ x, v) ∈ closure (frechetValueGraph σ) := by
  rfl

/-- For a proper lower semicontinuous objective, every Fréchet subgradient is a
limiting subgradient. -/
public theorem frechet_subset_limiting {σ : E → EReal} {x : E}
    (_hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (_hLsc : LowerSemicontinuous σ) : frechet σ x ⊆ limiting σ x := by
  -- A fixed Fréchet subgradient and its base point give constant sequences.
  intro subgradient hFrechet
  exact mem_limiting_iff.mpr ⟨fun _ ↦ x, fun _ ↦ subgradient, fun _ ↦ hFrechet,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- For a proper lower semicontinuous objective, the limiting subdifferential at
each point is closed. -/
public theorem isClosed_limiting {σ : E → EReal} {x : E}
    (_hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (_hLsc : LowerSemicontinuous σ) : IsClosed (limiting σ x) := by
  -- Fix both the base point and its objective value to take a closed slice.
  have hSlice : limiting σ x = (fun slope ↦ (x, σ x, slope)) ⁻¹' closure (frechetValueGraph σ) :=
    Set.ext fun _ ↦ mem_limiting_iff_mem_valueGraph_closure
  rw [hSlice]
  exact isClosed_closure.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- For a proper lower semicontinuous objective, the limit of a sequence of points
and their limiting subgradients still gives a limiting subgradient when the
objective values converge to the objective value at the limit point. -/
public theorem mem_limiting_of_tendsto {σ : E → EReal} {x v : E}
    (_hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (_hLsc : LowerSemicontinuous σ)
    {z : ℕ → E × E}
    (hGraph : ∀ k, (z k).2 ∈ limiting σ (z k).1)
    (hPairs : Tendsto z atTop (𝓝 (x, v)))
    (hValues : Tendsto (fun k ↦ σ (z k).1) atTop (𝓝 (σ x))) :
    v ∈ limiting σ x := by
  -- All three coordinates converge, including the value coordinate supplied by hValues.
  have hTriples : Tendsto (fun k ↦ ((z k).1, σ (z k).1, (z k).2)) atTop (𝓝 (x, σ x, v)) :=
    hPairs.fst_nhds.prodMk_nhds (hValues.prodMk_nhds hPairs.snd_nhds)
  exact mem_limiting_iff_mem_valueGraph_closure.mpr
    (isClosed_closure.mem_of_tendsto hTriples
      (Eventually.of_forall fun k ↦ mem_limiting_iff_mem_valueGraph_closure.mp (hGraph k)))

/-- Fermat's rule puts zero in the limiting subdifferential of a proper lower
semicontinuous objective at a finite-valued local minimizer. -/
public theorem zero_mem_limiting_of_isLocalMin {σ : E → EReal} {x : E}
    (hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (hLsc : LowerSemicontinuous σ)
    (hFinite : σ x < ⊤) (hLocalMin : IsLocalMin σ x) :
    0 ∈ limiting σ x := by
  -- The local minimum inequality is affine lower support with slope zero.
  refine frechet_subset_limiting hProper hLsc (mem_frechet_iff.mpr
    ⟨hProper.1 x, hFinite, ?_⟩)
  intro ε hε
  have hMin : ∀ᶠ point in 𝓝 x, σ x ≤ σ point := hLocalMin
  refine hMin.mono ?_
  intro point hPoint
  have hError : ⟪(0 : E), point - x⟫ - ε * ‖point - x‖ ≤ 0 := by
    rw [inner_zero_left, sub_nonpos]
    exact mul_nonneg hε.le (norm_nonneg _)
  have hBound := add_le_add_right (EReal.coe_le_coe hError) (σ x)
  simp only [EReal.coe_zero, add_zero] at hBound
  exact hBound.trans hPoint

/-- For a proper lower semicontinuous objective, a convergent sequence of critical
points has a critical limit when its objective values converge to the value at
the limit point. -/
public theorem mem_criticalSet_of_tendsto {σ : E → EReal} {x : E}
    (hProper : (∀ y, σ y ≠ ⊥) ∧ ∃ y, σ y < ⊤)
    (hLsc : LowerSemicontinuous σ)
    {xSeq : ℕ → E} (hCritical : ∀ k, xSeq k ∈ criticalSet σ)
    (hPoints : Tendsto xSeq atTop (𝓝 x))
    (hValues : Tendsto (σ ∘ xSeq) atTop (𝓝 (σ x))) :
    x ∈ criticalSet σ := by
  -- The pairs formed by critical points and zero slopes lie in the limiting graph.
  apply mem_criticalSet_iff.mpr
  exact mem_limiting_of_tendsto hProper hLsc (z := fun k ↦ (xSeq k, 0))
    (fun k ↦ mem_criticalSet_iff.mp (hCritical k))
    (hPoints.prodMk_nhds tendsto_const_nhds) hValues

end Subdifferential
