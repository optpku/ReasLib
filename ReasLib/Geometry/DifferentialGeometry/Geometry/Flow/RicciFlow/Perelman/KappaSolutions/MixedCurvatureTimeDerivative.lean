/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.Estimates.RoundDerivatives
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativesJetBridge
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomials

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology

universe u

theorem closedOpen_carrier_inter_Iic_leftEndpoint {T : ℝ} (hT : 0 < T) :
    (RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic 0 = {0} := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcar, hle⟩
    exact le_antisymm hle hcar.1
  · rintro rfl
    exact ⟨⟨le_rfl, hT⟩, le_rfl⟩

private theorem not_uniqueDiffWithinAt_singleton_zero :
    ¬ UniqueDiffWithinAt ℝ ({0} : Set ℝ) 0 := by
  intro h
  have hcone : ∀ y ∈ tangentConeAt ℝ ({0} : Set ℝ) 0, y = 0 := by
    intro y hy
    obtain ⟨α, l, hl, c, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
    have hzero : ∀ᶠ n in l, d n = 0 := by
      filter_upwards [hds] with n hn
      simpa using hn
    have hlim : Tendsto (fun n => c n • d n) l (𝓝 0) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hzero] with n hn
      simp [hn]
    exact tendsto_nhds_unique hcd hlim
  have hspan : (Submodule.span ℝ (tangentConeAt ℝ ({0} : Set ℝ) 0) : Set ℝ) ⊆ {0} := by
    intro y hy
    exact Submodule.span_induction (p := fun z _ => z = 0)
      (fun z hz => hcone z hz) rfl
      (fun a b _ _ ha hb => by rw [ha, hb, add_zero])
      (fun a b _ hb => by rw [hb, smul_zero]) hy
  have hd : Dense ({0} : Set ℝ) := h.dense_tangentConeAt.mono hspan
  have huniv : (Set.univ : Set ℝ) = {0} := by rw [← hd.closure_eq, closure_singleton]
  have h10 : (1 : ℝ) = 0 := by
    simpa using congrArg (fun s : Set ℝ => (1 : ℝ) ∈ s) huniv
  norm_num at h10

theorem derivWithin_closedOpen_inter_Iic_leftEndpoint (f : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    derivWithin f ((RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic 0) 0 = 0 := by
  rw [closedOpen_carrier_inter_Iic_leftEndpoint hT]
  exact derivWithin_zero_of_not_uniqueDiffWithinAt not_uniqueDiffWithinAt_singleton_zero

theorem derivWithin_id_closedOpen_leftEndpoint (T : ℝ) (hT : 0 < T) :
    derivWithin (fun s : ℝ => s) ((RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic 0) 0 =
        0 ∧
      derivWithin (fun s : ℝ => s) (RealTimeInterval.closedOpen 0 T hT).carrier 0 = 1 := by
  refine ⟨derivWithin_closedOpen_inter_Iic_leftEndpoint (fun s : ℝ => s) hT, ?_⟩
  exact ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ico (0 : ℝ) T 0 ⟨le_rfl, hT⟩)

theorem closedOpen_carrier_inter_Iic_ssubset {T t : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Ioo 0 T) :
    (RealTimeInterval.closedOpen 0 T hT).carrier ∩ Set.Iic t ⊂
      (RealTimeInterval.closedOpen 0 T hT).carrier := by
  refine ⟨Set.inter_subset_left, fun hsub => ?_⟩
  have hmid : (t + T) / 2 ∈ (RealTimeInterval.closedOpen 0 T hT).carrier :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgt : t < (t + T) / 2 := by linarith [ht.2]
  exact absurd (Set.mem_of_mem_inter_right (hsub hmid)) (not_le.mpr hgt)

theorem derivWithin_abs_Icc_inter_Iic_ne_derivWithin_abs_Icc :
    derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0) 0 ≠
      derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 := by
  have hset : Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0 = Set.Icc (-1 : ℝ) 0 := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by linarith⟩, h2⟩
  have hleft : derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1 ∩ Set.Iic 0) 0 = -1 := by
    rw [hset]
    have hder : HasDerivWithinAt (fun s : ℝ => |s|) (-1) (Set.Icc (-1 : ℝ) 0) 0 :=
      (hasDerivWithinAt_neg (0 : ℝ) (Set.Icc (-1 : ℝ) 0)).congr_of_mem
        (fun s hs => abs_of_nonpos hs.2) ⟨by norm_num, le_rfl⟩
    exact hder.derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 0) 0 ⟨by norm_num, le_rfl⟩)
  have hright : derivWithin (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 = 0 := by
    have hnot : ¬ DifferentiableWithinAt ℝ (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0 :=
      fun hd => not_differentiableAt_abs_zero
        (hd.differentiableAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)))
    rw [derivWithin_zero_of_not_differentiableWithinAt hnot]
  rw [hleft, hright]
  norm_num

theorem not_forall_derivWithin_inter_Iic_eq :
    ¬ (∀ (f : ℝ → ℝ) (s : Set ℝ) (t : ℝ), derivWithin f (s ∩ Set.Iic t) t = derivWithin f s t) :=
  fun h => derivWithin_abs_Icc_inter_Iic_ne_derivWithin_abs_Icc
    (h (fun s : ℝ => |s|) (Set.Icc (-1 : ℝ) 1) 0)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

open Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

theorem high_curvature_derivatives_of_mixedCurvatureNorm_bound (a b : ℕ)
    (h : ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [T2Space (TangentBundle I3 M)] (T : ℝ) (hT : 0 < T)
        (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
        (_hS : IsSolutionOn S) (_o : TangentOrientationSection M),
        ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ x t, t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
          ∀ y ∈ riemannianBallOf (I := I3) (S.base.metric t) x
              (eta / Real.sqrt (S.scalar t x)),
            0 < S.scalar t y ∧
              mixedCurvatureNorm
                  S a b t y ≤
                C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b)) :
    ∃ C eta : ℝ, 0 < C ∧ 0 < eta ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [T2Space (TangentBundle I3 M)] (T : ℝ) (hT : 0 < T)
        (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
        (_hS : IsSolutionOn S) (_o : TangentOrientationSection M),
        ∃ Q0 : ℝ, 0 < Q0 ∧ ∀ J : MixedCurvatureJet S, ∀ x t,
          t ∈ Set.Ioo 0 T → Q0 ≤ S.scalar t x →
          ∀ y ∈ riemannianBallOf (I := I3) (S.base.metric t) x
              (eta / Real.sqrt (S.scalar t x)),
            0 < S.scalar t y ∧ J.norm a b t y ≤
              C * Real.rpow (S.scalar t y) (1 + (a : ℝ) / 2 + b) := by
  obtain ⟨C, eta, hC, heta, hbound⟩ := h
  refine ⟨C, eta, hC, heta, ?_⟩
  intro M _ _ _ _ _ _ _ T hT S hS o
  obtain ⟨Q0, hQ0, hmain⟩ := hbound M T hT S hS o
  refine ⟨Q0, hQ0, fun J x t ht hQ y hy => ?_⟩
  obtain ⟨hpos, hnorm⟩ := hmain x t ht hQ y hy
  have hbridge : J.norm a b t y =
      mixedCurvatureNorm
        S a b t y :=
    DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.mixedCurvatureJet_norm_eq_of_mem
      S hS J a b y (Or.inl (by simpa only [RealTimeInterval.closedOpen] using ht))
  exact ⟨hpos, by rw [hbridge]; exact hnorm⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
