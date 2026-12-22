/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Morrey.HigherOrder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Iterated
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Iterated

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace EuclideanIteratedEmbedding

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {d : ℕ} [NeZero d]

local notation "EuN" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private lemma cutoff_memWkp_two
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {χ : EuN → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_compact : HasCompactSupport χ)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    (k : ℕ) (hu : MemWkp (d := d) k 2 u Ω) :
    MemWkp (d := d) k 2 (fun x => χ x * u x) (Metric.ball x₀ (2 * R)) := by
  have h2R_pos : (0 : ℝ) < 2 * R := by linarith
  have hball_open : IsOpen (Metric.ball x₀ (2 * R)) := Metric.isOpen_ball
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hu_ball : MemWkp (d := d) k 2 u (Metric.ball x₀ (2 * R)) :=
    MemWkp.mono_set (d := d) hp_one hball_open hball hu
  obtain ⟨C, _hC_nn, hC_bound⟩ :=
    Euclidean.exists_iter_deriv_bound_of_smooth_compactSupport (d := d) hχ hχ_compact k
  have hχ_bound : ∀ j ≤ k, ∀ x ∈ Metric.ball x₀ (2 * R),
      ‖iteratedFDeriv ℝ j χ x‖ ≤ C := fun j hj x _ => hC_bound j hj x
  exact MemWkp.smul_smooth_bounded (d := d) k hp_one hball_open hχ hχ_bound hu_ball

private theorem exists_contDiff_m_rep_ball
    {x₀ : EuN} {R : ℝ} (hR : 0 < R)
    {u : EuN → ℝ} {Ω : Set EuN}
    (hball : Metric.ball x₀ (2 * R) ⊆ Ω)
    (m s : ℕ) (hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * 2)
    (hu : MemWkp (d := d) (m + 1 + s) 2 u Ω) :
    ∃ f : EuN → ℝ,
      ContDiff ℝ m f ∧
      u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
  classical
  have h2R_pos : (0 : ℝ) < 2 * R := by linarith
  have hball_open : IsOpen (Metric.ball x₀ (2 * R)) := Metric.isOpen_ball
  obtain ⟨χ, hχ_smooth, hχ_compact, _hχ_range, hχ_one, hχ_support⟩ :=
    Internal.exists_cutoff_ball (d := d) hR
  set v : EuN → ℝ := fun x => χ x * u x with hv_def
  have hv_memWkp : MemWkp (d := d) (m + 1 + s) 2 v (Metric.ball x₀ (2 * R)) :=
    cutoff_memWkp_two (d := d) hR hχ_smooth hχ_compact hball (m + 1 + s) hu
  have h_support_subset : Function.support v ⊆ Function.support χ := by
    intro x hx
    have hvx : v x ≠ 0 := hx
    intro hχx
    exact hvx (by simp [hv_def, hχx])
  have hv_support_subset_χ : tsupport v ⊆ tsupport χ := closure_mono h_support_subset
  have hv_support_closed : tsupport v ⊆ Metric.closedBall x₀ (3 * R / 2) :=
    hv_support_subset_χ.trans hχ_support
  have hcball_subset_ball :
      Metric.closedBall x₀ (3 * R / 2) ⊆ Metric.ball x₀ (2 * R) := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith
  have hv_support_ball : tsupport v ⊆ Metric.ball x₀ (2 * R) :=
    hv_support_closed.trans hcball_subset_ball
  have hv_compact : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (x := x₀) (3 * R / 2))
      ((subset_tsupport _).trans hv_support_closed)
  obtain ⟨p₀, hp₀_one, hp₀_lt, h_d_lt_kp₀, hp₀_regularity⟩ :=
    RegularExponent.exists_regular_exponent_below
      (d : ℝ) (s + 1) (by omega) (by norm_num : (1 : ℝ) < 2) hs
  have hv_mem_two : MemWkp (d := d) (m + 1 + s) 2 v
      (Metric.ball x₀ (2 * R)) := hv_memWkp
  have hp₀_le_two_enn : ENNReal.ofReal p₀ ≤ (2 : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num, ENNReal.ofReal_natCast]; rfl]
    exact ENNReal.ofReal_le_ofReal hp₀_lt.le
  have hp₀_one_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p₀ := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from by simp]
    exact ENNReal.ofReal_le_ofReal hp₀_one
  have hv_mem_p₀ : MemWkp (d := d) (m + 1 + s) (ENNReal.ofReal p₀) v
      (Metric.ball x₀ (2 * R)) :=
    EuclideanIteratedMonoExp.memWkp_mono_exponent_of_tsupport_subset (d := d)
      (m + 1 + s) hball_open Metric.isClosed_closedBall
      ((measure_closedBall_lt_top (x := x₀) (r := 3 * R / 2)).ne)
      hp₀_one_enn hp₀_le_two_enn hv_support_closed hv_mem_two
  obtain ⟨q, _hq_one, hq_dim, hv_mem_q⟩ :=
    Internal.tower_to_supercritical (d := d) hball_open m s hp₀_one hp₀_regularity
      h_d_lt_kp₀ hv_compact hv_support_ball hv_mem_p₀
  obtain ⟨f, hf_cdiff, hf_ae⟩ :=
    EuclideanMorrey.morrey_iteratedFDeriv_representative (d := d) (p := q)
      (x₀ := x₀) (R := 2 * R) (u := v) hq_dim h2R_pos m hv_mem_q
  refine ⟨f, hf_cdiff, ?_⟩
  have h_ball_eq : Metric.ball x₀ (2 * R / 4) = Metric.ball x₀ (R / 2) := by
    congr 1; ring
  have hu_eq_v : u =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] v := by
    refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet)).mpr ?_
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    have hx_closed : x ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_ball] at hx
      rw [Metric.mem_closedBall]
      linarith
    simp only [hv_def, hχ_one x hx_closed, one_mul]
  have hv_eq_f : v =ᵐ[volume.restrict (Metric.ball x₀ (R / 2))] f := by
    rw [← h_ball_eq]
    exact hf_ae
  exact hu_eq_v.trans hv_eq_f

private theorem exists_contDiffOn_rep_nhd_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) {x : EuN} (hx : x ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ f : EuN → ℝ,
        ContDiffOn ℝ m f (Metric.ball x r) ∧
        u =ᵐ[volume.restrict (Metric.ball x r)] f := by
  have hmk : m < k := by
    exact_mod_cast (show (m : ℝ) < k by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  let s := k - m - 1
  have hks : m + 1 + s = k := by dsimp [s]; omega
  have hs : (d : ℝ) < ((s + 1 : ℕ) : ℝ) * 2 := by
    have hcast : (m : ℝ) + 1 + (s : ℝ) = (k : ℝ) := by exact_mod_cast hks
    push_cast
    linarith
  obtain ⟨ρ, hρ_pos, hρ_subset⟩ := Metric.isOpen_iff.mp hΩ x hx
  set R : ℝ := ρ / 4 with hR_def
  have hR_pos : 0 < R := by rw [hR_def]; linarith
  have hball_subset : Metric.ball x (2 * R) ⊆ Ω := by
    intro y hy
    refine hρ_subset ?_
    rw [Metric.mem_ball] at hy ⊢
    have h2R : 2 * R ≤ ρ := by rw [hR_def]; linarith
    exact lt_of_lt_of_le hy h2R
  obtain ⟨f, hf, hfae⟩ :=
    exists_contDiff_m_rep_ball (d := d) hR_pos hball_subset m s hs (hks.symm ▸ hu)
  exact ⟨R / 2, by linarith, fun y hy => hball_subset (by
    rw [Metric.mem_ball] at hy ⊢; linarith), f, hf.contDiffOn, hfae⟩

private theorem exists_contDiffOn_ae_eq_of_memWkp_two_of_neZero
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ∃ u_smooth : EuN → ℝ,
      ContDiffOn ℝ m u_smooth Ω ∧
      u =ᵐ[volume.restrict Ω] u_smooth := by
  classical
  have h_choice : ∀ x : Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : EuN) r ⊆ Ω ∧
      ∃ f : EuN → ℝ,
        ContDiffOn ℝ m f (Metric.ball (x : EuN) r) ∧
        u =ᵐ[volume.restrict (Metric.ball (x : EuN) r)] f := fun x =>
    exists_contDiffOn_rep_nhd_of_memWkp_two (d := d) hΩ hkm hu x.2
  choose rad hrad_pos hball_subset frep hfrep_cdiff hfrep_ae using h_choice
  set S : Ω → Set EuN := fun x => Metric.ball (x : EuN) (rad x) with hS_def
  have hS_open : ∀ x : Ω, IsOpen (S x) := fun x => Metric.isOpen_ball
  have hS_subset : ∀ x : Ω, S x ⊆ Ω := hball_subset
  have hx_mem_S : ∀ x : Ω, (x : EuN) ∈ S x := fun x => by
    rw [hS_def]; exact Metric.mem_ball_self (hrad_pos x)
  have hΩ_subset_iUnion : Ω ⊆ ⋃ x : Ω, S x := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem_S ⟨y, hy⟩⟩
  have hfrep_cont : ∀ x : Ω, ContinuousOn (frep x) (S x) := fun x =>
    (hfrep_cdiff x).continuousOn
  have h_consistent : ∀ (x y : Ω) (z : EuN) (hzx : z ∈ S x) (hzy : z ∈ S y),
      frep x z = frep y z := by
    intro x y z hzx hzy
    set W : Set EuN := S x ∩ S y with hW_def
    have hW_open : IsOpen W := (hS_open x).inter (hS_open y)
    have hW_sub_x : W ⊆ S x := Set.inter_subset_left
    have hW_sub_y : W ⊆ S y := Set.inter_subset_right
    have hae_x : u =ᵐ[volume.restrict W] frep x :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_x (hfrep_ae x)
    have hae_y : u =ᵐ[volume.restrict W] frep y :=
      ae_restrict_of_ae_restrict_of_subset hW_sub_y (hfrep_ae y)
    have hae_xy : frep x =ᵐ[volume.restrict W] frep y := (hae_x.symm).trans hae_y
    have h_eqOn : Set.EqOn (frep x) (frep y) W :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae_xy hW_open
        ((hfrep_cont x).mono hW_sub_x) ((hfrep_cont y).mono hW_sub_y)
    exact h_eqOn ⟨hzx, hzy⟩
  set gΩ : ↥Ω → ℝ :=
    Set.iUnionLift S (fun x z => frep x (z : EuN))
      (fun x y z hzx hzy => h_consistent x y z hzx hzy) Ω hΩ_subset_iUnion
    with hgΩ_def
  set u_smooth : EuN → ℝ := fun y => if h : y ∈ Ω then gΩ ⟨y, h⟩ else 0
    with hu_smooth_def
  have h_u_smooth_eq : ∀ (x : Ω) (z : EuN), z ∈ S x →
      u_smooth z = frep x z := by
    intro x z hz
    have hz_Ω : z ∈ Ω := hS_subset x hz
    have h_lift : gΩ ⟨z, hz_Ω⟩ = frep x (z : EuN) :=
      Set.iUnionLift_of_mem (S := S) (T := (Ω : Set EuN)) ⟨z, hz_Ω⟩ hz
    rw [hu_smooth_def]
    simp only [hz_Ω, dite_eq_left]
    exact h_lift
  refine ⟨u_smooth, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn ?_
    intro y hy
    refine ⟨S ⟨y, hy⟩, hS_open ⟨y, hy⟩, hx_mem_S ⟨y, hy⟩, ?_⟩
    refine ((hfrep_cdiff ⟨y, hy⟩).mono (Set.inter_subset_right)).congr ?_
    intro z hz
    exact h_u_smooth_eq ⟨y, hy⟩ z hz.2
  · obtain ⟨T, hT_countable, hT_cover⟩ :=
      TopologicalSpace.isOpen_iUnion_countable S hS_open
    have hΩ_sub_biUnion : Ω ⊆ ⋃ x ∈ T, S x := by
      rw [hT_cover]; exact hΩ_subset_iUnion
    have hae_each : ∀ x ∈ T, u =ᵐ[volume.restrict (S x)] u_smooth := by
      intro x _hxT
      have h1 : u =ᵐ[volume.restrict (S x)] frep x := hfrep_ae x
      refine h1.trans ?_
      refine (ae_restrict_iff' (hS_open x).measurableSet).mpr ?_
      exact Filter.Eventually.of_forall fun z hz => (h_u_smooth_eq x z hz).symm
    have hae_biUnion :
        u =ᵐ[volume.restrict (⋃ x ∈ T, S x)] u_smooth :=
      (MeasureTheory.ae_eq_restrict_biUnion_iff S hT_countable u u_smooth).mpr
        hae_each
    exact hae_biUnion.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hΩ_sub_biUnion le_rfl))

omit [NeZero d] in
theorem exists_contDiffOn_ae_eq_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ∃ v : EuN → ℝ, ContDiffOn ℝ m v Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  by_cases hd : d = 0
  · subst d
    have heq : u = fun _ => u 0 := funext fun x => congrArg u (Subsingleton.elim x 0)
    exact ⟨u, heq ▸ contDiffOn_const, EventuallyEq.rfl⟩
  · let : NeZero d := ⟨hd⟩
    exact exists_contDiffOn_ae_eq_of_memWkp_two_of_neZero hΩ hkm hu

omit [NeZero d] in
theorem contDiffOn_of_continuousOn_of_memWkp_two
    {u : EuN → ℝ} {Ω : Set EuN} (hΩ : IsOpen Ω) {m k : ℕ}
    (hkm : (m : ℝ) + (d : ℝ) / 2 < k) (hu_cont : ContinuousOn u Ω)
    (hu : MemWkp (d := d) k 2 u Ω) :
    ContDiffOn ℝ m u Ω := by
  obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_memWkp_two hΩ hkm hu
  exact hv.congr (Measure.eqOn_open_of_ae_eq huv hΩ hu_cont hv.continuousOn)

end EuclideanIteratedEmbedding
end Sobolev
end Analysis
end DifferentialGeometry

end
