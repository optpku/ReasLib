/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.GoodFrame
import Mathlib.Analysis.Calculus.FDeriv.Extend

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

open DifferentialGeometry.Topology.ClosedOrientedManifold

universe u
variable (P : OrientedThreeStage.{u})

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.normSq_continuous_in_frame {Q : Type*} [TopologicalSpace Q] {r : ℕ}
    (p : P.Carrier) (b : Module.Basis (Fin 3) ℝ ThreeSpace)
    (x : Q → P.Carrier) (g : Q → P.Metric)
    (A : (q : Q) → Tensor0SSpace r ThreeModel (x q))
    (hx : ∀ q, x q ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)
    (hg : ∀ i j, Continuous (fun q => (g q).inner (x q)
      ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame b i (x q))
      ((trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame b j (x q))))
    (hA : ∀ n : Fin r → Fin 3, Continuous (fun q => A q (fun k =>
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame b (n k) (x q)))) :
    Continuous (fun q => normSq0S (g q) (x q) r (A q)) := by
  classical
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
  let G : Q → Matrix (Fin 3) (Fin 3) ℝ := fun q => gramE e (g q) b (x q)
  have hG : Continuous G := continuous_pi fun i => continuous_pi fun j => hg i j
  have hd : ∀ q, (G q).det ≠ 0 := fun q => (gramE_posDef e (g q) b (hx q)).det_pos.ne'
  have hInv : Continuous (fun q => (G q)⁻¹) := by
    have h := (hG.matrix_det.inv₀ hd).smul hG.matrix_adjugate
    change Continuous (fun q => (G q).det⁻¹ • (G q).adjugate) at h
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv] using h
  have hEntry : ∀ i j, Continuous (fun q => (G q)⁻¹ i j) :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp hInv)
  let F : Q → ℝ := fun q =>
    ∑ n : Fin r → Fin 3, ∑ m : Fin r → Fin 3,
      (∏ k : Fin r, (G q)⁻¹ (n k) (m k)) *
        A q (fun k => e.localFrame b (n k) (x q)) *
        A q (fun k => e.localFrame b (m k) (x q))
  have hF : Continuous F := by
    apply continuous_finsetSum
    intro n _
    apply continuous_finsetSum
    intro m _
    exact ((continuous_finsetProd _ fun k _ => hEntry (n k) (m k)).mul (hA n)).mul (hA m)
  have heq : (fun q => normSq0S (g q) (x q) r (A q)) = F := by
    funext q
    rw [normSq0S_eq_coord (g q) (x q) r
      ((e.isLocalFrameOn_localFrame_baseSet ThreeModel 1 b).toBasisAt (hx q))
      (fun i j => (G q)⁻¹ i j) (gramInv_inverse e (g q) b (hx q)) (A q)]
    simp only [coordInner0S, tensor0SComponent_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  rw [heq]
  exact hF

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.tensorFamily_frame_continuousOn {r : ℕ} {J : Set ℝ}
    {A : (t : ℝ) → (x : P.Carrier) → Tensor0SSpace r ThreeModel x}
    (hA : tensor0SFamilyContinuousOnSet r J A) (p : P.Carrier)
    (b : Module.Basis (Fin 3) ℝ ThreeSpace) (n : Fin r → Fin 3) :
    ContinuousOn (fun q : ℝ × P.Carrier => A q.1 q.2 (fun k =>
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame b (n k) q.2))
      (J ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet) := by
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
  let Q := ↥(J ×ˢ e.baseSet)
  rw [continuousOn_iff_continuous_domRestrict]
  apply hA.eval_continuous
    (continuous_fst.comp continuous_subtype_val) (fun q : Q => q.2.1)
    (continuous_snd.comp continuous_subtype_val)
  intro k
  exact ((e.isLocalFrameOn_localFrame_baseSet ThreeModel ∞ b).contMDiffOn (n k)).continuousOn
    |>.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun q : Q => q.2.2)

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.tensorFamily_normSq_continuousOn {r : ℕ} {J : Set ℝ} {g : ℝ → P.Metric}
    {A : (t : ℝ) → (x : P.Carrier) → Tensor0SSpace r ThreeModel x}
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (hA : tensor0SFamilyContinuousOnSet r J A) :
    ContinuousOn (fun q : ℝ × P.Carrier => normSq0S (g q.1) q.2 r (A q.1 q.2))
      (J ×ˢ univ) := by
  intro q hq
  let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) q.2
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hx : q.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q.2
  have hlocal : ContinuousOn
      (fun z : ℝ × P.Carrier => normSq0S (g z.1) z.2 r (A z.1 z.2))
      (J ×ˢ e.baseSet) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine P.normSq_continuous_in_frame (Q := ↥(J ×ˢ e.baseSet)) q.2 b
      (fun z => z.1.2) (fun z => g z.1.1)
      (fun z => A z.1.1 z.1.2) (fun z => z.2.2) ?_ ?_
    · intro i j
      have h := continuousOn_iff_continuous_domRestrict.mp
        (P.tensorFamily_frame_continuousOn hg q.2 b ![i, j])
      simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    · intro n
      exact continuousOn_iff_continuous_domRestrict.mp
        (P.tensorFamily_frame_continuousOn hA q.2 b n)
  have hn : J ×ˢ e.baseSet ∈ 𝓝[J ×ˢ (univ : Set P.Carrier)] q := by
    rw [mem_nhdsWithin]
    refine ⟨univ ×ˢ e.baseSet, isOpen_univ.prod e.open_baseSet, ⟨mem_univ _, hx⟩, ?_⟩
    intro z hz
    exact ⟨hz.2.1, hz.1.2⟩
  exact (hlocal q ⟨hq.1, hx⟩).mono_of_mem_nhdsWithin hn

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.ClosedSlab.riemannNorm_continuousOn {u v : ℝ} (G : P.ClosedSlab u v) :
    ContinuousOn (fun q : ℝ × P.Carrier =>
      Real.sqrt (normSq0S (G.flow.base.metric q.1) q.2 4 (G.flow.base.rm04 q.1 q.2)))
      (Icc u v ×ˢ univ) :=
  (P.tensorFamily_normSq_continuousOn G.equation.smoothMetric.metricTensor_cont
    G.equation.rm04Cont).sqrt

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.ClosedSlab.curvature_bound {u v : ℝ} (G : P.ClosedSlab u v) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc u v, ∀ x : P.Carrier,
      Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (G.flow.base.rm04 t x)) ≤ K := by
  have hcompact : IsCompact (Icc u v ×ˢ (univ : Set P.Carrier)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨K, hK⟩ := (hcompact.image_of_continuousOn (G.riemannNorm_continuousOn P)).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun t ht x => ?_⟩
  exact (hK ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage

open Filter
open DifferentialGeometry.Topology.ClosedOrientedManifold

universe u

variable {P : OrientedThreeStage.{u}}

namespace IncomingSlab

open DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab

variable {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab.continuousOn_ricciAt
    (x : P.Carrier) (X Y : TangentSpace ThreeModel x) :
    ContinuousOn (fun t => G.flow.ricciAt t x (vec2 X Y)) (Ico a s) := by
  have heval := tensor0SFamilyContinuousOnSet.eval_continuous
    (I := ThreeModel) (M := P.Carrier) (s := 2) G.equation.ricciCont
    (P := Ico a s) (τ := fun t => t.1) (b := fun _ => x)
    continuous_subtype_val (fun t => t.2) continuous_const
    (v := fun i _ => vec2 X Y i) (fun _ => continuous_const)
  rw [continuousOn_iff_continuous_domRestrict]
  exact heval

end IncomingSlab

private theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.hasDerivWithinAt_of_continuousOn_Ico
    {a s : ℝ} (has : a < s) {f F : ℝ → ℝ}
    (hf : ContinuousOn f (Ico a s)) (hF : ContinuousOn F (Ico a s))
    (hderiv : ∀ t ∈ Ioo a s, HasDerivWithinAt f (F t) (Ico a s) t) :
    HasDerivWithinAt f (F a) (Ici a) a := by
  have hd (t : ℝ) (ht : t ∈ Ioo a s) : HasDerivAt f (F t) t :=
    (hderiv t ht).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hdiff : DifferentiableOn ℝ f (Ioo a s) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have hFlim0 : Tendsto F (𝓝[Ioo a s] a) (𝓝 (F a)) :=
    (hF.continuousWithinAt ⟨le_rfl, has⟩).mono_left
      (nhdsWithin_mono a fun t ht => ⟨ht.1.le, ht.2⟩)
  have hFlim : Tendsto F (𝓝[>] a) (𝓝 (F a)) := by
    rwa [nhdsWithin_Ioo_eq_nhdsGT has] at hFlim0
  refine hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
    ((hf.continuousWithinAt ⟨le_rfl, has⟩).mono fun t ht => ⟨ht.1.le, ht.2⟩)
    (Ioo_mem_nhdsGT has) ?_
  refine hFlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT has] with t ht
  exact (hd t ht).deriv.symm

namespace IncomingSlab

open DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab

variable {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ClosedOrientedManifold.IncomingSlab.hasDerivWithinAt_inner_at_start
    (x : P.Carrier) (X Y : TangentSpace ThreeModel x) :
    HasDerivWithinAt (fun t => (G.flow.base.metric t).inner x X Y)
      (-2 * G.flow.ricciAt a x (vec2 X Y)) (Ici a) a := by
  refine hasDerivWithinAt_of_continuousOn_Ico
    (f := fun t : ℝ => (G.flow.base.metric t).inner x X Y)
    (F := fun t : ℝ => -2 * G.flow.ricciAt t x (vec2 X Y)) G.lt ?_ ?_ ?_
  · have h : ContinuousOn (fun t : ℝ => (G.flow.base.metric t).inner x X Y) (Ico a s) :=
      G.equation.smoothMetric.coeff_cont x X Y
    exact h
  · exact continuousOn_const.mul (G.continuousOn_ricciAt x X Y)
  · intro t ht
    exact G.equation.equation ⟨t, ht⟩ x X Y

end IncomingSlab

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage
