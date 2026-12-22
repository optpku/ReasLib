/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.EmbeddedDisc
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Whitney charts and cancellation of an opposite-sign pair

A filling in the level set gives a Whitney disc. Its normal frame yields a chart
in which the local move removes two transverse intersections of opposite sign and
preserves the signed count.
-/

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)

namespace DifferentialGeometry.Topology

open scoped Manifold ContDiff _root_.Topology

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_disc_of_simplyConnected {Y : Set M} (hY : SimplyConnectedSpace ↥Y) (γ : ℝ → M)
    (hγ : Continuous γ) (hγY : ∀ θ, γ θ ∈ Y) (hper : ∀ θ, γ (θ + 1) = γ θ) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → M, ContinuousOn F (Metric.closedBall 0 1) ∧
      MapsTo F (Metric.closedBall 0 1) Y ∧
      ∀ θ : ℝ, F (WithLp.toLp 2 ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)]) = γ θ := by
  classical
  have h1 : γ 1 = γ 0 := by simpa using hper 0
  let y0 : Y := ⟨γ 0, hγY 0⟩
  let L : Path y0 y0 :=
    { toFun := fun t => ⟨γ t, hγY t⟩
      continuous_toFun := (hγ.comp continuous_subtype_val).subtype_mk _
      source' := by ext; simp [y0]
      target' := by ext; simp [y0, h1] }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic L (Path.refl y0)
  let H' : unitInterval × unitInterval → M := fun p => (H p : M)
  have hH'c : Continuous H' := continuous_subtype_val.comp H.continuous
  have hH'Y : ∀ p, H' p ∈ Y := fun p => (H p).2
  have hH'0 : ∀ t : unitInterval, H' (0, t) = γ t := fun t => by
    have := H.apply_zero t
    exact congrArg Subtype.val this
  have hH'1 : ∀ t : unitInterval, H' (1, t) = γ 0 := fun t => by
    have := H.apply_one t
    exact congrArg Subtype.val this
  have hH'src : ∀ s : unitInterval, H' (s, 0) = γ 0 := fun s => congrArg Subtype.val (H.source s)
  have hH'tgt : ∀ s : unitInterval, H' (s, 1) = γ 0 := fun s => congrArg Subtype.val (H.target s)
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]
  have hnorm2 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = √(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    intro x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have hcn : ∀ t, ‖c t‖ = 1 := by
    intro t
    rw [hnorm2]
    simp [c]
  have hcc : Continuous c := by
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun a : ℝ => Real.cos (2 * Real.pi * a)
      fun_prop
    · change Continuous fun a : ℝ => Real.sin (2 * Real.pi * a)
      fun_prop
  have hcper : ∀ t, c (Int.fract t) = c t := by
    intro t
    have e : 2 * Real.pi * Int.fract t = 2 * Real.pi * t - (⌊t⌋ : ℤ) * (2 * Real.pi) := by
      rw [Int.fract]; ring
    simp only [c, e, Real.cos_periodic.sub_int_mul_eq, Real.sin_periodic.sub_int_mul_eq]
  let P : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun p =>
    (1 - (p.1 : ℝ)) • c p.2
  have hPn : ∀ p, ‖P p‖ = 1 - (p.1 : ℝ) := by
    intro p
    simp only [P, norm_smul, hcn, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith [unitInterval.le_one p.1])
  have hPball : ∀ p, P p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, hPn]
    linarith [unitInterval.nonneg p.1]
  let P' : unitInterval × unitInterval → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun p => ⟨P p, hPball p⟩
  have hPc : Continuous P := by
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hcc.comp (continuous_subtype_val.comp continuous_snd))
  have hP'c : Continuous P' := hPc.subtype_mk _
  have hP'surj : Function.Surjective P' := by
    rintro ⟨z, hz⟩
    rw [mem_closedBall_zero_iff] at hz
    by_cases hz0 : z = 0
    · refine ⟨(1, 0), Subtype.ext ?_⟩
      simp [P', P, hz0]
    · let w : ℂ := ⟨z.ofLp 0, z.ofLp 1⟩
      have hwn : ‖w‖ = ‖z‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hnorm2]
      have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hwn
        linarith
      let t : ℝ := Int.fract (Complex.arg w / (2 * Real.pi))
      have ht : c t = c (Complex.arg w / (2 * Real.pi)) := hcper _
      have hcos : Real.cos (2 * Real.pi * t) = z.ofLp 0 / ‖z‖ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) ht
        simp only [c] at this
        simp only [Matrix.cons_val_zero] at this
        rw [this, mul_div_cancel₀ _ (by positivity), Complex.cos_arg hw0, hwn]
      have hsin : Real.sin (2 * Real.pi * t) = z.ofLp 1 / ‖z‖ := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) ht
        simp only [c] at this
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
        rw [this, mul_div_cancel₀ _ (by positivity), Complex.sin_arg, hwn]
      refine ⟨(⟨1 - ‖z‖, by constructor <;> linarith⟩,
        ⟨t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩), Subtype.ext ?_⟩
      ext i
      fin_cases i
      · simp only [P', P, c, sub_sub_cancel, PiLp.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [hcos]; field_simp
      · simp only [P', P, c, sub_sub_cancel, PiLp.smul_apply, smul_eq_mul]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hsin]; field_simp
  have hfib : ∀ p q, P p = P q → H' p = H' q := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ hpq
    have hss : s = s' := by
      have := congrArg norm hpq
      rw [hPn, hPn] at this
      exact Subtype.ext (by simpa using this)
    subst hss
    by_cases hs1 : (s : ℝ) = 1
    · have : s = 1 := Subtype.ext hs1
      subst this
      rw [hH'1, hH'1]
    · have hne : (1 - (s : ℝ)) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
      have hct : c t = c t' := smul_right_injective _ hne hpq
      have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 0) hct
      have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) hct
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc0 hc1)
      have hk' : (t : ℝ) - t' = k := by
        have hpi : (2 * Real.pi) ≠ 0 := by positivity
        apply mul_left_cancel₀ hpi
        linarith
      have ht0 := unitInterval.nonneg t
      have ht1 := unitInterval.le_one t
      have ht0' := unitInterval.nonneg t'
      have ht1' := unitInterval.le_one t'
      have hkl : (-1 : ℝ) ≤ k := by linarith
      have hku : (k : ℝ) ≤ 1 := by linarith
      have hkl' : (-1 : ℤ) ≤ k := by exact_mod_cast hkl
      have hku' : k ≤ 1 := by exact_mod_cast hku
      obtain hk0 | hk0 | hk0 : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      · subst hk0
        have e1 : t = 0 := Subtype.ext (by push_cast at hk'; change (t : ℝ) = 0; linarith)
        have e2 : t' = 1 := Subtype.ext (by push_cast at hk'; change (t' : ℝ) = 1; linarith)
        subst e1 e2
        rw [hH'src, hH'tgt]
      · subst hk0
        have : t = t' := Subtype.ext (by push_cast at hk'; linarith)
        rw [this]
      · subst hk0
        have e1 : t = 1 := Subtype.ext (by push_cast at hk'; change (t : ℝ) = 1; linarith)
        have e2 : t' = 0 := Subtype.ext (by push_cast at hk'; change (t' : ℝ) = 0; linarith)
        subst e1 e2
        rw [hH'src, hH'tgt]
  have hq : Topology.IsQuotientMap P' := hP'c.isClosedMap.isQuotientMap hP'c hP'surj
  let g : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M :=
    fun x => H' (Classical.choose (hP'surj x))
  have hg : ∀ p, g (P' p) = H' p := fun p =>
    hfib _ _ (congrArg Subtype.val (Classical.choose_spec (hP'surj (P' p))))
  have hgc : Continuous g := by
    rw [hq.continuous_iff]
    have : g ∘ P' = H' := funext hg
    rw [this]
    exact hH'c
  have hgY : ∀ x, g x ∈ Y := fun x => hH'Y _
  refine ⟨fun z => if h : z ∈ Metric.closedBall 0 1 then g ⟨z, h⟩ else γ 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hgc using 1
    funext x
    change (if h : (x : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 then g ⟨x, h⟩
      else γ 0) = g x
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  · intro z hz
    simp only [hz, dite_true]
    exact hgY _
  · intro θ
    have hmem : c θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_closedBall_zero_iff, hcn]
    have hθ : (⟨c θ, hmem⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        P' (0, ⟨Int.fract θ, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) := by
      apply Subtype.ext
      simp [P', P, hcper]
    change (if h : c θ ∈ Metric.closedBall 0 1 then g ⟨c θ, h⟩ else γ 0) = γ θ
    split_ifs
    rw [hθ, hg, hH'0]
    have e : θ = Int.fract θ + (⌊θ⌋ : ℤ) * 1 := by rw [Int.fract]; ring
    conv_rhs => rw [e]
    exact ((show Function.Periodic γ 1 from hper).int_mul _ _).symm

namespace GradientLikeStrip

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

private theorem exists_continuous_kernel_frame : ∀ {d r' s : ℕ} (K : Set (Fin d → ℝ)), IsCompact K → Convex ℝ K →
    ∀ (B : (Fin d → ℝ) → Matrix (Fin r') (Fin (n - 1)) ℝ), ContinuousOn B K →
    (∀ y ∈ K, Function.Surjective (B y).mulVec) → s + r' = n - 1 →
    ∃ F : (Fin d → ℝ) → Fin s → (Fin (n - 1) → ℝ), ContinuousOn F K ∧
      ∀ y ∈ K, LinearIndependent ℝ (F y) ∧ ∀ i, (B y).mulVec (F y i) = 0 := by
  classical
  intro d r' s K hK hKc B hB hsurj hsN
  have hGpd : ∀ y ∈ K, (B y * (B y).transpose).PosDef := by
    intro y hy
    have h := Matrix.PosDef.mul_conjTranspose_self (B y) ?_
    · rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    · intro x x' hxx'
      have hsub : Matrix.vecMul (x - x') (B y) = 0 := by
        rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 hxx'
      obtain ⟨v, hv⟩ := hsurj y hy (x - x')
      have h0 : (x - x') ⬝ᵥ (x - x') = 0 := by
        calc (x - x') ⬝ᵥ (x - x') = (x - x') ⬝ᵥ (B y).mulVec v := by rw [hv]
          _ = Matrix.vecMul (x - x') (B y) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
          _ = 0 := by rw [hsub, zero_dotProduct]
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)
  have hGdet : ∀ y ∈ K, (B y * (B y).transpose).det ≠ 0 := fun y hy => (hGpd y hy).det_pos.ne'
  let Φ : Matrix (Fin r') (Fin (n - 1)) ℝ → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun X =>
    1 - X.transpose * (((X * X.transpose).det)⁻¹ • (X * X.transpose).adjugate) * X
  have hΦinv : ∀ X : Matrix (Fin r') (Fin (n - 1)) ℝ, (X * X.transpose).det ≠ 0 →
      Φ X = 1 - X.transpose * (X * X.transpose)⁻¹ * X := by
    intro X hX
    simp only [Φ, Matrix.inv_def, Ring.inverse_eq_inv']
  have hΦc : ContinuousOn Φ {X | (X * X.transpose).det ≠ 0} := by
    have hΨ : Continuous (fun p : ℝ × Matrix (Fin r') (Fin (n - 1)) ℝ =>
        1 - p.2.transpose * (p.1 • (p.2 * p.2.transpose).adjugate) * p.2) := by
      refine continuous_const.sub ?_
      refine Continuous.matrix_mul (Continuous.matrix_mul continuous_snd.matrix_transpose ?_)
        continuous_snd
      exact continuous_fst.smul (Continuous.matrix_adjugate
        (continuous_snd.matrix_mul continuous_snd.matrix_transpose))
    have hc : ContinuousOn (fun X : Matrix (Fin r') (Fin (n - 1)) ℝ => ((X * X.transpose).det)⁻¹)
        {X | (X * X.transpose).det ≠ 0} :=
      ((continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_det).continuousOn.inv₀
        fun X hX => hX
    refine (hΨ.comp_continuousOn (hc.prodMk continuousOn_id)).congr fun X _ => ?_
    simp only [Φ, Function.comp_apply, id]
  let P : (Fin d → ℝ) → (Fin (n - 1) → ℝ) →L[ℝ] (Fin (n - 1) → ℝ) := fun y =>
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Φ (B y)))
  have hPapp : ∀ y v, P y v = (Φ (B y)).mulVec v := fun y v => rfl
  have hPc : ContinuousOn P K := by
    rw [continuousOn_clm_apply]
    intro v
    simp only [hPapp]
    have h1 : ContinuousOn (fun y => Φ (B y)) K := hΦc.comp hB fun y hy => hGdet y hy
    exact (continuous_id.matrix_mulVec continuous_const).comp_continuousOn h1
  have hQ : ∀ y ∈ K, B y * Φ (B y) = 0 := by
    intro y hy
    rw [hΦinv _ (hGdet y hy), Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hGdet y hy)),
      Matrix.one_mul, sub_self]
  have hPidem : ∀ y ∈ K, (P y).comp (P y) = P y := by
    intro y hy
    ext1 v
    rw [ContinuousLinearMap.comp_apply, hPapp, hPapp, Matrix.mulVec_mulVec]
    congr 1
    have h := hQ y hy
    nth_rewrite 1 [hΦinv _ (hGdet y hy)]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ (B y), h, Matrix.mul_zero, sub_zero]
  have hrange : ∀ y ∈ K, LinearMap.range (P y : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ)) =
      LinearMap.ker (Matrix.mulVecLin (B y)) := by
    intro y hy
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      change (B y).mulVec ((Φ (B y)).mulVec u) = 0
      rw [Matrix.mulVec_mulVec, hQ y hy, Matrix.zero_mulVec]
    · intro hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      refine ⟨v, ?_⟩
      change (Φ (B y)).mulVec v = v
      rw [hΦinv _ (hGdet y hy), Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_zero, sub_zero]
  have hrank : ∀ y ∈ K,
      Module.finrank ℝ (LinearMap.range (P y : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin (n - 1) → ℝ))) = s := by
    intro y hy
    rw [hrange y hy]
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (B y))
    have htop : LinearMap.range (Matrix.mulVecLin (B y)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      exact hsurj y hy
    rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  obtain ⟨F, hFc, hF⟩ := exists_frame_of_projections hK hKc P hPc hPidem hrank
  refine ⟨F, hFc, fun y hy => ⟨(hF y hy).1, fun i => ?_⟩⟩
  have h := (hF y hy).2 i
  rw [hrange y hy, LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
  exact h

private theorem linearIndependent_finCons_of_kernel_and_orthogonal : ∀ {N m' r : ℕ} (hN : N = m' + 1) (A : Matrix (Fin r) (Fin (n - 1)) ℝ)
    (x h : Fin (n - 1) → ℝ) (F : Fin m' → Fin (n - 1) → ℝ) (S : Fin N → Fin (n - 1) → ℝ),
    (∀ i : Fin N, S i = if hi : (i : ℕ) = 0 then h else F ⟨(i : ℕ) - 1, by omega⟩) →
    A.mulVec x ≠ 0 → A.mulVec h = 0 → (∀ i, A.mulVec (F i) = 0) → h ≠ 0 →
    (∀ i, h ⬝ᵥ F i = 0) → LinearIndependent ℝ F →
    LinearIndependent ℝ (Fin.cons x S : Fin (N + 1) → Fin (n - 1) → ℝ) := by
  classical
  intro N m' r hN A x h F S hS hAx hAh hAF hh0 hhF hF
  subst hN
  have hS' : S = Fin.cons h F := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hS]; simp
    · rw [hS]
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Fin.cons_succ,
        Nat.add_sub_cancel]
  rw [hS', linearIndependent_finCons, linearIndependent_finCons]
  let dl : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => h ⬝ᵥ v
      map_add' := dotProduct_add _
      map_smul' := fun t v => by simp [dotProduct_smul] }
  refine ⟨⟨hF, fun hmem => ?_⟩, fun hmem => ?_⟩
  · have hle : Submodule.span ℝ (Set.range F) ≤ LinearMap.ker dl := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hhF i
    exact hh0 (dotProduct_self_eq_zero.1 (hle hmem))
  · have hle : Submodule.span ℝ (Set.range (Fin.cons h F : Fin (m' + 1) → Fin (n - 1) → ℝ)) ≤
        LinearMap.ker (Matrix.mulVecLin A) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hAh
      · simpa using hAF j
    exact hAx (by simpa using hle hmem)

private theorem linearIndependent_of_orthogonal_cons : ∀ {d N m' : ℕ} (hN : N = m' + 1) (h : Fin d → ℝ) (F : Fin m' → Fin d → ℝ)
    (S : Fin N → Fin d → ℝ),
    (∀ i : Fin N, S i = if hi : (i : ℕ) = 0 then h else F ⟨(i : ℕ) - 1, by omega⟩) →
    h ≠ 0 → (∀ i, h ⬝ᵥ F i = 0) → LinearIndependent ℝ F → LinearIndependent ℝ S := by
  classical
  intro d N m' hN h F S hS hh0 hhF hF
  subst hN
  have hS' : S = Fin.cons h F := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hS]; simp
    · rw [hS]
      simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Fin.cons_succ,
        Nat.add_sub_cancel]
  rw [hS', linearIndependent_finCons]
  let dl : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => h ⬝ᵥ v
      map_add' := dotProduct_add _
      map_smul' := fun t v => by simp [dotProduct_smul] }
  refine ⟨hF, fun hmem => ?_⟩
  have hle : Submodule.span ℝ (Set.range F) ≤ LinearMap.ker dl := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hhF i
  exact hh0 (dotProduct_self_eq_zero.1 (hle hmem))

private theorem sign_eq_of_continuousOn_nonzero : ∀ (φ : ℝ → ℝ) (a' b' : ℝ), a' ≤ b' → ContinuousOn φ (Icc a' b') →
    (∀ t ∈ Icc a' b', φ t ≠ 0) → SignType.sign (φ a') = SignType.sign (φ b') := by
  classical
  intro φ a' b' hab hc h0
  have ha := h0 a' ⟨le_rfl, hab⟩
  have hb := h0 b' ⟨hab, le_rfl⟩
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb'
  · rw [sign_neg ha', sign_neg hb']
  · obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hab hc ⟨ha'.le, hb'.le⟩
    exact absurd hφt (h0 t ht)
  · obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' hab hc ⟨hb'.le, ha'.le⟩
    exact absurd hφt (h0 t ht)
  · rw [sign_pos ha', sign_pos hb']

private theorem sign_blockMat_mul_kernel_complement {ℓ k : ℕ} (hℓn : ℓ ≤ n - 1)
    (hk : k = ℓ) (A : Matrix (Fin k) (Fin (n - 1)) ℝ)
    (SL : Fin ℓ → Fin (n - 1) → ℝ) (SR : Fin (n - 1 - ℓ) → Fin (n - 1) → ℝ)
    (hSR : LinearIndependent ℝ SR) (hASR : ∀ i, A.mulVec (SR i) = 0) :
    let Nmat : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
      Matrix.of fun a j => if h : (a : ℕ) < ℓ then A (Fin.cast hk.symm ⟨a, h⟩) j else
        SR ⟨(a : ℕ) - ℓ, by omega⟩ j
    let Qm : Matrix (Fin ℓ) (Fin ℓ) ℝ :=
      Matrix.of fun a b => A.mulVec (SL b) (Fin.cast hk.symm a)
    SignType.sign (blockMat SL SR).det * SignType.sign Nmat.det = SignType.sign Qm.det := by
  classical
  intro Nmat Qm
  let e' : Fin (n - 1) ≃ Fin ℓ ⊕ Fin (n - 1 - ℓ) :=
    (finCongr (by omega : n - 1 = ℓ + (n - 1 - ℓ))).trans finSumFinEquiv.symm
  let Gm : Matrix (Fin (n - 1 - ℓ)) (Fin (n - 1 - ℓ)) ℝ := Matrix.of fun a b => SR a ⬝ᵥ SR b
  let Cm : Matrix (Fin (n - 1 - ℓ)) (Fin ℓ) ℝ := Matrix.of fun a b => SR a ⬝ᵥ SL b
  have hre : Matrix.reindex e' e' (Nmat * blockMat (SL) (SR)) =
      Matrix.fromBlocks (Qm) 0 Cm Gm := by
    have hNr1 : ∀ (i : Fin (n - 1)) (a : Fin ℓ), (i : ℕ) = a →
        (fun k => Nmat i k) = A (Fin.cast hk.symm a) := by
      intro i a hia
      funext k
      have hi : (i : ℕ) < ℓ := by omega
      simp only [Nmat, Matrix.of_apply, hi, ↓reduceDIte]
      congr 2
      exact Fin.ext hia
    have hNr2 : ∀ (i : Fin (n - 1)) (a : Fin (n - 1 - ℓ)), (i : ℕ) = ℓ + a →
        (fun k => Nmat i k) = SR a := by
      intro i a hia
      funext k
      have hi : ¬ (i : ℕ) < ℓ := by omega
      simp only [Nmat, Matrix.of_apply, hi, ↓reduceDIte]
      have hb : (⟨(i : ℕ) - ℓ, by omega⟩ : Fin (n - 1 - ℓ)) = a := Fin.ext (by simp only; omega)
      rw [hb]
    have hXc1 : ∀ (j : Fin (n - 1)) (b : Fin ℓ), (j : ℕ) = b →
        (fun k => blockMat (SL) (SR) k j) = SL b := by
      intro j b hjb
      funext k
      have hj : (j : ℕ) < ℓ := by omega
      simp only [blockMat, Matrix.of_apply, hj, ↓reduceDIte]
      have hb : (⟨(j : ℕ), hj⟩ : Fin ℓ) = b := Fin.ext hjb
      rw [hb]
    have hXc2 : ∀ (j : Fin (n - 1)) (b : Fin (n - 1 - ℓ)), (j : ℕ) = ℓ + b →
        (fun k => blockMat (SL) (SR) k j) = SR b := by
      intro j b hjb
      funext k
      have hj : ¬ (j : ℕ) < ℓ := by omega
      simp only [blockMat, Matrix.of_apply, hj, ↓reduceDIte]
      have hb : (⟨(j : ℕ) - ℓ, by omega⟩ : Fin (n - 1 - ℓ)) = b := Fin.ext (by simp only; omega)
      rw [hb]
    have hmul : ∀ i j, (Nmat * blockMat (SL) (SR)) i j =
        (fun k => Nmat i k) ⬝ᵥ (fun k => blockMat (SL) (SR) k j) := fun i j => rfl
    have hv1 : ∀ a : Fin ℓ, ((e'.symm (Sum.inl a) : Fin (n - 1)) : ℕ) = a := fun a => by simp [e']
    have hv2 : ∀ a : Fin (n - 1 - ℓ), ((e'.symm (Sum.inr a) : Fin (n - 1)) : ℕ) = ℓ + a :=
      fun a => by simp [e']
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr1 _ a (hv1 a), hXc1 _ b (hv1 b),
        Matrix.fromBlocks_apply₁₁]
      rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr1 _ a (hv1 a), hXc2 _ b (hv2 b),
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact congrFun (hASR b) _
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr2 _ a (hv2 a), hXc1 _ b (hv1 b),
        Matrix.fromBlocks_apply₂₁]
      rfl
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, hmul, hNr2 _ a (hv2 a), hXc2 _ b (hv2 b),
        Matrix.fromBlocks_apply₂₂]
      rfl
  have hGm : 0 < Gm.det := by
    let Sm : Matrix (Fin (n - 1)) (Fin (n - 1 - ℓ)) ℝ := Matrix.of fun k b => SR b k
    have hinj : Function.Injective Sm.mulVec := by
      intro c₁ c₂ h
      have h' : ∑ b, (c₁ - c₂) b • SR b = 0 := by
        funext k
        have := congrFun h k
        simp only [Sm, Matrix.mulVec, dotProduct, Matrix.of_apply] at this
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib, Pi.zero_apply, mul_comm (c₁ _), mul_comm (c₂ _)]
        rw [this, sub_self]
      funext b
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hSR) _ h' b)
    have hpd := Matrix.PosDef.conjTranspose_mul_self Sm hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpd
    have hG : Sm.transpose * Sm = Gm := by
      ext a b
      simp only [Sm, Gm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
    rw [← hG]
    exact hpd.det_pos
  have h1 := congrArg Matrix.det hre
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_mul] at h1
  rw [← sign_mul, mul_comm, h1, sign_mul, sign_pos hGm, mul_one]

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem mfderiv_comp_eq_zero_of_constant_path (ψ : (Fin 2 → ℝ) → M) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : M → F) (C : F)
    (y : Fin 2 → ℝ) (γ : ℝ → Fin 2 → ℝ) (u : Fin 2 → ℝ),
    MDifferentiableAt I 𝓘(ℝ, F) G (ψ y) → MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I ψ y →
    γ 0 = y → HasDerivAt γ u 0 → (∀ᶠ t in 𝓝 (0 : ℝ), G (ψ (γ t)) = C) →
    mfderiv I 𝓘(ℝ, F) G (ψ y) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y u) = 0 := by
  classical
  intro F _ _ G C y γ u hG hψ hγ0 hγ hC
  subst hγ0
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) γ 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight u) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt
  have h2 := (hG.hasMFDerivAt.comp (γ 0) hψ.hasMFDerivAt).comp 0 h1
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ((G ∘ ψ) ∘ γ) 0 0 := by
    have : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun _ : ℝ => C) 0 0 := hasMFDerivAt_const _ _
    exact this.congr_of_eventuallyEq (hC.mono fun t ht => ht)
  have h4 := h2.mfderiv.symm.trans h3.mfderiv
  have h5 := congrArg (fun L : ℝ →L[ℝ] F => L 1) h4
  have h6 : ((1 : ℝ →L[ℝ] ℝ).smulRight u) 1 = u := by simp
  calc _ = (mfderiv I 𝓘(ℝ, F) G (ψ (γ 0))) ((mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ (γ 0))
        (((1 : ℝ →L[ℝ] ℝ).smulRight u) 1)) := by rw [h6]
    _ = 0 := h5

omit [T2Space M] [I.Boundaryless] in
private theorem continuousOn_mfderiv_apply_tangent_family : ∀ {r : ℕ} (G : M → EuclideanSpace ℝ (Fin r)) (O : Set M), IsOpen O →
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ G O → ∀ {d : ℕ} (S : Set (Fin d → ℝ))
    (φ : (Fin d → ℝ) → M) (v : (Fin d → ℝ) → Fin n → ℝ), MapsTo φ S O →
    ContinuousOn (fun y => (⟨φ y, v y⟩ : TangentBundle I M)) S →
    ContinuousOn (fun y => mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G (φ y) (v y)) S := by
  classical
  intro r G O hO hG d S φ v hφ hv
  have h1 := hG.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
  have h2 : ContinuousOn (fun y => tangentMapWithin I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G O
      (⟨φ y, v y⟩ : TangentBundle I M)) S :=
    h1.comp hv (fun y hy => hφ hy)
  have h3 : ContinuousOn (fun y => (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (tangentMapWithin I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G O
      (⟨φ y, v y⟩ : TangentBundle I M))).2) S :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph _).continuous.comp_continuousOn h2)
  refine h3.congr fun y hy => ?_
  change _ = ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin r)))
      (tangentMapWithin I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G O
      (⟨φ y, v y⟩ : TangentBundle I M))).2
  rw [tangentMapWithin_eq_tangentMap (hO.uniqueMDiffOn _ (hφ hy))
    ((hG.contMDiffAt (hO.mem_nhds (hφ hy))).mdifferentiableAt (by simp))]
  rfl

theorem whitney_corner_frames (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w₁ w₂ : Fin (D.chart q hq).k → ℝ} (hw₁ : w₁ ∈ D.sardZeros p hq ε c hp)
    (hw₂ : w₂ ∈ D.sardZeros p hq ε c hp) (hs₁ : D.sardSign p hq ε c hp w₁ = 1)
    (hs₂ : D.sardSign p hq ε c hp w₂ = -1)
    (Wd : D.WhitneyDisc c hp hq ε
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁)))
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂))))
    (E : (Fin 2 → ℝ) → Fin (n - 1) → (Fin n → ℝ))
    (hEc : ∀ j, ContinuousOn (fun y => (⟨Wd.ψ y, E y j⟩ : TangentBundle I M)) whitneyHalf)
    (hEf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y j) = 0)
    (hEi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (E y)) :
    ∃ (T : (Fin 2 → ℝ) → Fin 2 → (Fin (n - 1) → ℝ)) (SL : (Fin 2 → ℝ) → Fin ℓ → (Fin (n - 1) → ℝ))
      (SR : (Fin 2 → ℝ) → Fin (n - 1 - ℓ) → (Fin (n - 1) → ℝ)),
      IsWhitneyFrame hℓ (by omega) T SL SR ∧
      (∀ y ∈ whitneyHalf, ∀ i, frameVec E y (T y i) =
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) : Fin n → ℝ)) ∧
      (∀ y ∈ whitneyHalf, y 1 = 0 → ∀ i,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (Wd.ψ y)
          (frameVec E y (SL y i)) = 0) ∧
      ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ i,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (Wd.ψ y)
          (frameVec E y (SR y i)) = 0 := by
  classical
  have iCSq : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (D.chart q hq).k)) :=
    IsBoundedSMul.continuousSMul
  have iCSp : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (D.chart p hp).k)) :=
    IsBoundedSMul.continuousSMul
  obtain ⟨hε, -, -, hrmp8, hrmq8, -, hU⟩ := id hv
  have hpab : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hqab : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hac : a ≤ c := by linarith only [hpab.1, hε, hc₁]
  have hcb : c ≤ b := by linarith only [hqab.2, hε, hc₂]
  have hUL : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨by linarith only [hy.1, hc₁], hy.2⟩
  have hUR : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨hy.1, by linarith only [hy.2, hc₂]⟩
  have hrmp : 2 * ε < D.rm p hp ^ 2 := by linarith only [hrmp8, hε]
  have hrmq : 2 * ε < D.rm q hq ^ 2 := by linarith only [hrmq8, hε]
  obtain ⟨OL, hOL, hSOL, hLCs, hsubL⟩ := leftCoord_submersion hf D hq hε hrmq hac hc₂.le hUL
  obtain ⟨OR, hOR, hSOR, hRCs, hsubR⟩ := rightCoord_submersion hf D hp hε hrmp hc₁.le hcb hUR
  have hHW : ∀ y ∈ whitneyHalf, y ∈ Wd.W := fun y hy => Wd.half_subset hy
  have hψs : ∀ y ∈ Wd.W, ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) I ∞ Wd.ψ y := fun y hy =>
    Wd.smooth.contMDiffAt (Wd.isOpen_W.mem_nhds hy)
  have hψd : ∀ y ∈ Wd.W, MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y := fun y hy =>
    (hψs y hy).mdifferentiableAt (by simp)
  have hψc : ContinuousOn Wd.ψ whitneyHalf := Wd.smooth.continuousOn.mono Wd.half_subset
  have hreg : ∀ y ∈ Wd.W, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) ≠ 0 := by
    intro y hy h0
    have hfy := Wd.level y hy
    have hu := D.unit (Wd.ψ y) (by simp [hfy, hac, hcb])
      (fun x hx => hU _ ⟨by rw [hfy]; exact hc₁.le, by rw [hfy]; exact hc₂.le⟩ x hx)
    rw [h0] at hu
    simp at hu
  have hspanE : ∀ y ∈ whitneyHalf, ∀ v : Fin n → ℝ, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) v = 0 →
      v ∈ Submodule.span ℝ (Set.range (E y)) := by
    intro y hy v hv
    let φ : (Fin n → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)
    have hφ0 : φ ≠ 0 := hreg y (hHW y hy)
    have hsurj : LinearMap.range (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) = ⊤ := by
      obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
        by_contra h
        exact hφ0 (ContinuousLinearMap.ext fun u => not_not.1 fun hu => h ⟨u, hu⟩)
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / φ u) • u, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
      field_simp
    have hker : Module.finrank ℝ (LinearMap.ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ)) = n - 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hle : Submodule.span ℝ (Set.range (E y)) ≤ LinearMap.ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hEf y hy j
    have heq : Submodule.span ℝ (Set.range (E y)) = LinearMap.ker (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) :=
      Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card (hEi y hy), Fintype.card_fin, hker])
    rw [heq]
    exact hv
  have hcoef : ∀ y ∈ whitneyHalf, ∀ v : Fin n → ℝ, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) v = 0 →
      ∃ c' : Fin (n - 1) → ℝ, frameVec E y c' = v := fun y hy v hv =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspanE y hy v hv)
  have hfvinj : ∀ y ∈ whitneyHalf, ∀ c₁ c₂ : Fin (n - 1) → ℝ, frameVec E y c₁ = frameVec E y c₂ →
      c₁ = c₂ := by
    intro y hy c₁ c₂ h
    have h' : ∑ k, (c₁ - c₂) k • E y k = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
    funext k
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hEi y hy) _ h' k)
  have hfvadd : ∀ y c₁ c₂, frameVec E y (c₁ + c₂) = frameVec E y c₁ + frameVec E y c₂ := by
    intro y c₁ c₂
    simp only [frameVec, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hfvsmul : ∀ y (t : ℝ) c₁, frameVec E y (t • c₁) = t • frameVec E y c₁ := by
    intro y t c₁
    simp only [frameVec, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hψlev : ∀ y ∈ Wd.W, ∀ u : Fin 2 → ℝ,
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y u) = 0 := by
    intro y hy u
    refine mfderiv_comp_eq_zero_of_constant_path Wd.ψ f c y (fun t => y + t • u) u ((hf.contMDiffAt).mdifferentiableAt (by simp))
      (hψd y hy) (by simp) ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
    · have hcont : Continuous (fun t : ℝ => y + t • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hW : (fun t : ℝ => y + t • u) ⁻¹' Wd.W ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (Wd.isOpen_W.mem_nhds (by simpa using hy))
      filter_upwards [hW] with t ht
      exact Wd.level _ ht
  have hψT : ∀ u : Fin 2 → ℝ, ContinuousOn (fun y => (⟨Wd.ψ y,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y u⟩ : TangentBundle I M)) whitneyHalf := by
    intro u
    have h1 := Wd.smooth.continuousOn_tangentMapWithin (by simp) Wd.isOpen_W.uniqueMDiffOn
    have h2 : Continuous (fun y : Fin 2 → ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 2 → ℝ)).symm (y, u))) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 2 → ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    refine (h1.comp h2.continuousOn (fun y hy => Wd.half_subset hy)).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [tangentMapWithin_eq_tangentMap (Wd.isOpen_W.uniqueMDiffOn _ (Wd.half_subset hy))
      (hψd y (Wd.half_subset hy))]
    rfl
  have hTex : ∀ i : Fin 2, ∃ cT : (Fin 2 → ℝ) → Fin (n - 1) → ℝ, ContinuousOn cT whitneyHalf ∧
      ∀ y ∈ whitneyHalf, frameVec E y (cT y) =
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) := by
    intro i
    exact exists_continuousOn_frameCoeff hψc hEc hEi (hψT _)
      (fun y hy => hspanE y hy _ (hψlev y (hHW y hy) _))
  choose cT hcTc hcT using hTex
  let T : (Fin 2 → ℝ) → Fin 2 → (Fin (n - 1) → ℝ) := fun y i => cT i y
  have hTc : ContinuousOn T whitneyHalf := continuousOn_pi.2 fun i => hcTc i
  have hTv : ∀ y ∈ whitneyHalf, ∀ i, frameVec E y (T y i) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) := fun y hy i => hcT i y hy
  have hTlin : ∀ y ∈ whitneyHalf, ∀ u : Fin 2 → ℝ, frameVec E y (u 0 • T y 0 + u 1 • T y 1) =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y u := by
    intro y hy u
    have hu : u = u 0 • (Pi.single 0 1 : Fin 2 → ℝ) + u 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
      funext i
      fin_cases i <;> simp
    rw [hfvadd, hfvsmul, hfvsmul, hTv y hy, hTv y hy]
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ) := mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y
    conv_rhs => rw [hu]
    have := L.map_add (u 0 • (Pi.single 0 1 : Fin 2 → ℝ)) (u 1 • (Pi.single 1 1 : Fin 2 → ℝ))
    rw [L.map_smul, L.map_smul] at this
    exact this.symm
  have hTi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (T y) := by
    intro y hy
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h1 := hTlin y hy g
    rw [hg] at h1
    have h0 : frameVec E y 0 = 0 := by simp [frameVec]
    rw [h0] at h1
    have h2 : g = 0 := Wd.immersion y (hHW y hy)
      (h1.symm.trans (ContinuousLinearMap.map_zero _).symm)
    intro i
    rw [h2]
    rfl
  clear_value T
  let dG : ∀ r : ℕ, (M → EuclideanSpace ℝ (Fin r)) → M →
      (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun r G x => mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) G x
  let Arow : ∀ r : ℕ, (M → EuclideanSpace ℝ (Fin r)) → (Fin 2 → ℝ) → Matrix (Fin r) (Fin (n - 1)) ℝ :=
    fun r G y => Matrix.of fun j k => dG r G (Wd.ψ y) (E y k) j
  have hArow : ∀ (r : ℕ) (G : M → EuclideanSpace ℝ (Fin r)) y (c' : Fin (n - 1) → ℝ) (j : Fin r),
      dG r G (Wd.ψ y) (frameVec E y c') j = (Arow r G y).mulVec c' j := by
    intro r G y c' j
    change EuclideanSpace.proj j (dG r G (Wd.ψ y) (∑ k, c' k • E y k)) = ∑ k, Arow r G y j k * c' k
    simp only [map_sum, map_smul, smul_eq_mul, Arow, Matrix.of_apply, mul_comm]
    rfl
  have hArowc : ∀ (r : ℕ) (G : M → EuclideanSpace ℝ (Fin r)) (O : Set M), IsOpen O →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞ G O → ∀ S ⊆ whitneyHalf,
      MapsTo Wd.ψ S O → ContinuousOn (Arow r G) S := by
    intro r G O hO hG S hS hSO
    have h1 : ∀ k, ContinuousOn (fun y => dG r G (Wd.ψ y) (E y k)) S := fun k =>
      continuousOn_mfderiv_apply_tangent_family G O hO hG S Wd.ψ (fun y => E y k) hSO ((hEc k).mono hS)
    refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).continuous.comp_continuousOn
      (h1 k))
  clear_value Arow
  have hkerA : ∀ (r : ℕ) (G : M → EuclideanSpace ℝ (Fin r)) y (c' : Fin (n - 1) → ℝ),
      dG r G (Wd.ψ y) (frameVec E y c') = 0 ↔ (Arow r G y).mulVec c' = 0 := by
    intro r G y c'
    constructor
    · intro h
      funext j
      rw [← hArow, h]
      rfl
    · intro h
      refine PiLp.ext fun j => ?_
      have := hArow r G y c' j
      rw [h] at this
      exact this
  let KD : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 1 = 0}
  have hKDmem : ∀ y, y ∈ KD ↔ y 0 ^ 2 ≤ 1 ∧ y 1 = 0 := by
    intro y
    simp only [KD, whitneyHalf, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨(le_add_of_nonneg_right (sq_nonneg (y 1))).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, by rw [h2]⟩, h2⟩
      rw [h2, zero_pow two_ne_zero, add_zero]
      exact h1
  have hKDh : KD ⊆ whitneyHalf := inter_subset_left
  have hKDcpt : IsCompact KD := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : KD = {y : Fin 2 → ℝ | y 0 ^ 2 ≤ 1} ∩ {y | y 1 = 0} := by
        ext y; rw [hKDmem]; rfl
      rw [this]
      exact (isClosed_le ((continuous_apply 0).pow 2) continuous_const).inter
        (isClosed_eq (continuous_apply 1) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun y hy => ?_
      rw [hKDmem] at hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      fin_cases i
      · simp only [Fin.zero_eta]
        exact abs_le_one_iff_mul_self_le_one.2 (by rw [← pow_two]; exact hy.1)
      · simp only [Fin.mk_one, hy.2, abs_zero]
        exact zero_le_one
  have hKDcvx : Convex ℝ KD := by
    intro x hx y hy s t hs ht hst
    rw [hKDmem] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero,
      and_true]
    have key : (s * x 0 + t * y 0) ^ 2 =
        s * x 0 ^ 2 + t * y 0 ^ 2 - s * t * (x 0 - y 0) ^ 2 := by
      have ht' : t = 1 - s := by linarith only [hst]
      subst ht'
      ring
    have h1 : s * x 0 ^ 2 ≤ s * 1 := mul_le_mul_of_nonneg_left hx.1 hs
    have h2 : t * y 0 ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left hy.1 ht
    rw [key]
    linarith only [h1, h2, mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 0 - y 0)), hst]
  have hKDW : ∀ y ∈ KD, y ∈ Wd.W := fun y hy => hHW y (hKDh hy)
  have hKDSL : ∀ y ∈ KD, Wd.ψ y ∈ D.leftSphere q hq ε c := fun y hy =>
    (Wd.memA y (hKDW y hy)).2 hy.2
  have hLC0 : ∀ y ∈ Wd.W, y 1 = 0 → D.leftCoord q hq ε (Wd.ψ y) = 0 := fun y hy h1 =>
    ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hc₂.le hUL (Wd.level y hy)).1
      ((Wd.memA y hy).2 h1)).1
  have hLCd : ∀ y ∈ KD, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
      (D.leftCoord q hq ε) (Wd.ψ y) := fun y hy =>
    (hLCs.contMDiffAt (hOL.mem_nhds (hSOL (hKDSL y hy)))).mdifferentiableAt (by simp)
  let AL := Arow (n - (D.chart q hq).k) (D.leftCoord q hq ε)
  have hALc : ContinuousOn AL KD :=
    hArowc _ _ OL hOL hLCs KD hKDh fun y hy => hSOL (hKDSL y hy)
  have hALs : ∀ y ∈ KD, Function.Surjective (AL y).mulVec := by
    intro y hy w
    obtain ⟨v, hv0, hvw⟩ := (hsubL _ (hKDSL y hy)).2 (WithLp.toLp 2 w)
    obtain ⟨c', hc'⟩ := hcoef y (hKDh hy) v hv0
    refine ⟨c', funext fun j => ?_⟩
    rw [← hArow, hc']
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)) => z j) hvw
  have hALT0 : ∀ y ∈ KD, (AL y).mulVec (T y 0) = 0 := by
    intro y hy
    rw [← hkerA, hTv y (hKDh hy)]
    refine mfderiv_comp_eq_zero_of_constant_path Wd.ψ (D.leftCoord q hq ε) 0 y (fun t => y + t • Pi.single 0 1) _ (hLCd y hy)
      (hψd y (hKDW y hy)) (by simp) ?_ ?_
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 2 → ℝ)).const_add y
    · have hcont : Continuous (fun t : ℝ => y + t • (Pi.single 0 1 : Fin 2 → ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hW : (fun t : ℝ => y + t • (Pi.single 0 1 : Fin 2 → ℝ)) ⁻¹' Wd.W ∈ 𝓝 (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds (Wd.isOpen_W.mem_nhds (by simpa using hKDW y hy))
      have hy1 : y 1 = 0 := hy.2
      filter_upwards [hW] with t ht
      exact hLC0 _ ht (by simp [hy1])
  have hALT1 : ∀ y ∈ KD, (AL y).mulVec (T y 1) ≠ 0 := by
    intro y hy h0
    rw [← hkerA, hTv y (hKDh hy)] at h0
    apply Wd.transA y (hKDW y hy) hy.2
    have hcomp := mfderiv_comp (I' := I) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))))
      y (hLCd y hy) (hψd y (hKDW y hy))
    rw [mfderiv_eq_fderiv] at hcomp
    have h1 : fderiv ℝ (fun y => D.leftCoord q hq ε (Wd.ψ y)) y =
        fderiv ℝ (D.leftCoord q hq ε ∘ Wd.ψ) y := rfl
    rw [h1]
    exact (DFunLike.congr_fun hcomp (Pi.single 1 1)).trans h0
  let BL : (Fin 2 → ℝ) → Matrix (Fin (n - (D.chart q hq).k + 1)) (Fin (n - 1)) ℝ := fun y =>
    Matrix.of (Fin.cons (T y 0) (AL y))
  have hBLc : ContinuousOn BL KD := by
    refine continuousOn_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (continuousOn_pi.1 hTc 0).mono hKDh
    · exact continuousOn_pi.1 hALc j
  have hT0ne : ∀ y ∈ whitneyHalf, T y 0 ≠ 0 := fun y hy => (hTi y hy).ne_zero 0
  have hBLs : ∀ y ∈ KD, Function.Surjective (BL y).mulVec := by
    intro y hy w
    obtain ⟨c', hc'⟩ := hALs y hy (Fin.tail w)
    have hTT : T y 0 ⬝ᵥ T y 0 ≠ 0 := fun h => hT0ne y (hKDh hy) (dotProduct_self_eq_zero.1 h)
    refine ⟨c' + ((w 0 - T y 0 ⬝ᵥ c') / (T y 0 ⬝ᵥ T y 0)) • T y 0, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change T y 0 ⬝ᵥ _ = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hTT]
      ring
    · have h1 : (BL y).mulVec (c' + ((w 0 - T y 0 ⬝ᵥ c') / (T y 0 ⬝ᵥ T y 0)) • T y 0) j.succ =
          (AL y).mulVec (c' + ((w 0 - T y 0 ⬝ᵥ c') / (T y 0 ⬝ᵥ T y 0)) • T y 0) j := rfl
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, hALT0 y hy, smul_zero, add_zero, hc']
      rfl
  obtain ⟨FL, hFLc, hFL⟩ := exists_continuous_kernel_frame (s := (D.chart q hq).k - 1 - 1) KD hKDcpt hKDcvx BL hBLc hBLs
    (by omega)
  have hFLT : ∀ y ∈ KD, ∀ i, T y 0 ⬝ᵥ FL y i = 0 := by
    intro y hy i
    exact congrFun ((hFL y hy).2 i) 0
  have hFLA : ∀ y ∈ KD, ∀ i, (AL y).mulVec (FL y i) = 0 := by
    intro y hy i
    funext j
    exact congrFun ((hFL y hy).2 i) j.succ
  let SL : (Fin 2 → ℝ) → Fin ℓ → (Fin (n - 1) → ℝ) := fun y i =>
    if h : (i : ℕ) = 0 then T y 0 else FL y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  have hSLdef : ∀ y (i : Fin ℓ), SL y i =
      if h : (i : ℕ) = 0 then T y 0 else FL y ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
    fun y i => rfl
  have hSLc : ContinuousOn SL KD := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases h : (i : ℕ) = 0
    · simp only [hSLdef, h, ↓reduceDIte]
      exact (continuousOn_pi.1 hTc 0).mono hKDh
    · simp only [hSLdef, h, ↓reduceDIte]
      exact continuousOn_pi.1 hFLc _
  have hSLA : ∀ y ∈ KD, ∀ i, (AL y).mulVec (SL y i) = 0 := by
    intro y hy i
    by_cases h : (i : ℕ) = 0
    · simp only [hSLdef, h, ↓reduceDIte]
      exact hALT0 y hy
    · simp only [hSLdef, h, ↓reduceDIte]
      exact hFLA y hy _
  have hindL : ∀ y ∈ KD, LinearIndependent ℝ
      (Fin.cons (T y 1) (SL y) : Fin (ℓ + 1) → Fin (n - 1) → ℝ) := fun y hy =>
    linearIndependent_finCons_of_kernel_and_orthogonal (m' := (D.chart q hq).k - 1 - 1) (by omega) (AL y) (T y 1) (T y 0) (FL y) (SL y)
      (hSLdef y) (hALT1 y hy) (hALT0 y hy) (hFLA y hy) (hT0ne y (hKDh hy)) (hFLT y hy)
      (hFL y hy).1
  clear_value SL BL
  let KA : Set (Fin 2 → ℝ) := whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
  have hKAh : KA ⊆ whitneyHalf := inter_subset_left
  have hKAW : ∀ y ∈ KA, y ∈ Wd.W := fun y hy => hHW y (hKAh hy)
  have hKASR : ∀ y ∈ KA, Wd.ψ y ∈ D.rightSphere p hp ε c := fun y hy =>
    (Wd.memB y (hKAW y hy)).2 hy.2
  have hRC0 : ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → D.rightCoord p hp ε (Wd.ψ y) = 0 :=
    fun y hy h1 => ((mem_rightSphere_iff_coord hf D hp hε hrmp hc₁.le hcb hUR
      (Wd.level y hy)).1 ((Wd.memB y hy).2 h1)).1
  have hRCd : ∀ y ∈ KA, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D.rightCoord p hp ε) (Wd.ψ y) := fun y hy =>
    (hRCs.contMDiffAt (hOR.mem_nhds (hSOR (hKASR y hy)))).mdifferentiableAt (by simp)
  let AR := Arow (D.chart p hp).k (D.rightCoord p hp ε)
  have hARc : ContinuousOn AR KA :=
    hArowc _ _ OR hOR hRCs KA hKAh fun y hy => hSOR (hKASR y hy)
  have hARs : ∀ y ∈ KA, Function.Surjective (AR y).mulVec := by
    intro y hy w
    obtain ⟨v, hv0, hvw⟩ := (hsubR _ (hKASR y hy)).2 (WithLp.toLp 2 w)
    obtain ⟨c', hc'⟩ := hcoef y (hKAh hy) v hv0
    refine ⟨c', funext fun j => ?_⟩
    rw [← hArow, hc']
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (D.chart p hp).k) => z j) hvw
  let hd : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ) := fun y => (-(y 1)) • T y 0 + y 0 • T y 1
  let rad : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ) := fun y => y 0 • T y 0 + y 1 • T y 1
  have hARhd : ∀ y ∈ KA, (AR y).mulVec (hd y) = 0 := by
    intro y hy
    have hu : hd y = (![-(y 1), y 0] : Fin 2 → ℝ) 0 • T y 0 + (![-(y 1), y 0] : Fin 2 → ℝ) 1 • T y 1 := by
      simp [hd]
    rw [← hkerA, hu, hTlin y (hKAh hy)]
    let γ : ℝ → Fin 2 → ℝ := fun t => ![y 0 * Real.cos t - y 1 * Real.sin t,
      y 0 * Real.sin t + y 1 * Real.cos t]
    have hγc : Continuous γ := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
      · simp only [γ, Fin.mk_one, Matrix.cons_val_one]; fun_prop
    have hγ0 : γ 0 = y := by
      funext i
      fin_cases i <;> simp [γ]
    refine mfderiv_comp_eq_zero_of_constant_path Wd.ψ (D.rightCoord p hp ε) 0 y γ _ (hRCd y hy) (hψd y (hKAW y hy)) hγ0 ?_ ?_
    · refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero]
        have h1 := ((Real.hasDerivAt_cos 0).const_mul (y 0)).sub ((Real.hasDerivAt_sin 0).const_mul (y 1))
        convert h1 using 1
        simp
      · simp only [γ, Fin.mk_one, Matrix.cons_val_one]
        have h1 := ((Real.hasDerivAt_sin 0).const_mul (y 0)).add ((Real.hasDerivAt_cos 0).const_mul (y 1))
        convert h1 using 1 <;> first | rfl | simp
    · have hW : γ ⁻¹' Wd.W ∈ 𝓝 (0 : ℝ) :=
        hγc.continuousAt.preimage_mem_nhds (Wd.isOpen_W.mem_nhds (by rw [hγ0]; exact hKAW y hy))
      have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
      filter_upwards [hW] with t ht
      refine hRC0 _ ht ?_
      simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one]
      have := Real.sin_sq_add_cos_sq t
      linear_combination (Real.cos t ^ 2 + Real.sin t ^ 2) * hy1 + this
  have hARrad : ∀ y ∈ KA, (AR y).mulVec (rad y) ≠ 0 := by
    intro y hy h0
    rw [← hkerA] at h0
    have hrad : rad y = y 0 • T y 0 + y 1 • T y 1 := rfl
    rw [hrad, hTlin y (hKAh hy)] at h0
    apply Wd.transB y (hKAW y hy) hy.2
    have hcomp := mfderiv_comp (I' := I) (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)))
      y (hRCd y hy) (hψd y (hKAW y hy))
    rw [mfderiv_eq_fderiv] at hcomp
    have h1 : fderiv ℝ (fun y => D.rightCoord p hp ε (Wd.ψ y)) y =
        fderiv ℝ (D.rightCoord p hp ε ∘ Wd.ψ) y := rfl
    rw [h1]
    exact (DFunLike.congr_fun hcomp y).trans h0
  have hhdne : ∀ y ∈ KA, hd y ≠ 0 := by
    intro y hy h0
    have h1 := Fintype.linearIndependent_iff.1 (hTi y (hKAh hy)) ![-(y 1), y 0]
      (by rw [Fin.sum_univ_two]; simpa [hd] using h0)
    have h2 := h1 0
    have h3 := h1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h2 h3
    have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
    rw [h2, h3] at hy1
    norm_num at hy1
  have hhdc : ContinuousOn hd KA := by
    have h0 := (continuousOn_pi.1 hTc 0).mono hKAh
    have h1 := (continuousOn_pi.1 hTc 1).mono hKAh
    exact ((continuous_apply 1).continuousOn.neg.smul h0).add ((continuous_apply 0).continuousOn.smul h1)
  let KΘ : Set (Fin 1 → ℝ) := Icc (fun _ => 0) (fun _ => Real.pi)
  have hKΘmem : ∀ t : Fin 1 → ℝ, t ∈ KΘ ↔ t 0 ∈ Icc (0 : ℝ) Real.pi := by
    intro t
    simp only [KΘ, mem_Icc, Pi.le_def, Fin.forall_fin_one]
  let ζ : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun t => ![Real.cos (t 0), Real.sin (t 0)]
  have hζc : Continuous ζ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [ζ, Fin.zero_eta, Matrix.cons_val_zero]; fun_prop
    · simp only [ζ, Fin.mk_one, Matrix.cons_val_one]; fun_prop
  have hζKA : MapsTo ζ KΘ KA := by
    intro t ht
    rw [hKΘmem] at ht
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [ζ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sq_add_sin_sq]
    · simp only [ζ, Matrix.cons_val_one]
      exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    · change (ζ t) 0 ^ 2 + (ζ t) 1 ^ 2 = 1
      simp only [ζ, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_sq_add_sin_sq]
  let ϑ : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun y _ => Real.arccos (y 0)
  have hϑc : Continuous ϑ := continuous_pi fun _ => Real.continuous_arccos.comp (continuous_apply 0)
  have hϑK : MapsTo ϑ KA KΘ := fun y _ =>
    (hKΘmem _).2 ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hζϑ : ∀ y ∈ KA, ζ (ϑ y) = y := by
    intro y hy
    have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy.2
    have hy2 : 0 ≤ y 1 := hy.1.2
    have hle : -1 ≤ y 0 ∧ y 0 ≤ 1 :=
      abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (by linarith only [sq_nonneg (y 1), hy1]))
    funext i
    fin_cases i
    · simp only [ζ, ϑ, Fin.zero_eta, Matrix.cons_val_zero]
      exact Real.cos_arccos hle.1 hle.2
    · simp only [ζ, ϑ, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Real.sin_arccos, show 1 - y 0 ^ 2 = y 1 ^ 2 by linarith only [hy1], Real.sqrt_sq hy2]
  have hζdef : ∀ t, ζ t = ![Real.cos (t 0), Real.sin (t 0)] := fun t => rfl
  clear_value ζ ϑ
  let BR : (Fin 1 → ℝ) → Matrix (Fin ((D.chart p hp).k + 1)) (Fin (n - 1)) ℝ := fun t =>
    Matrix.of (Fin.cons (hd (ζ t)) (AR (ζ t)))
  have hBRc : ContinuousOn BR KΘ := by
    refine continuousOn_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hhdc.comp hζc.continuousOn hζKA
    · exact (continuousOn_pi.1 hARc j).comp hζc.continuousOn hζKA
  have hBRs : ∀ t ∈ KΘ, Function.Surjective (BR t).mulVec := by
    intro t ht w
    let y := ζ t
    have hyKA : y ∈ KA := hζKA ht
    obtain ⟨c', hc'⟩ := hARs y hyKA (Fin.tail w)
    have hTT : hd y ⬝ᵥ hd y ≠ 0 := fun h => hhdne y hyKA (dotProduct_self_eq_zero.1 h)
    refine ⟨c' + ((w 0 - hd y ⬝ᵥ c') / (hd y ⬝ᵥ hd y)) • hd y, funext fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change hd y ⬝ᵥ _ = _
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hTT]
      ring
    · have h1 : (BR t).mulVec (c' + ((w 0 - hd y ⬝ᵥ c') / (hd y ⬝ᵥ hd y)) • hd y) j.succ =
          (AR y).mulVec (c' + ((w 0 - hd y ⬝ᵥ c') / (hd y ⬝ᵥ hd y)) • hd y) j := rfl
      rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, hARhd y hyKA, smul_zero, add_zero, hc']
      rfl
  have hKΘcpt : IsCompact KΘ := isCompact_Icc
  have hKΘcvx : Convex ℝ KΘ := convex_Icc _ _
  obtain ⟨FR, hFRc, hFR⟩ := exists_continuous_kernel_frame (s := n - 1 - ℓ - 1) KΘ hKΘcpt hKΘcvx BR hBRc hBRs (by omega)
  have hBRϑ : ∀ y ∈ KA, BR (ϑ y) = Matrix.of (Fin.cons (hd y) (AR y)) := by
    intro y hy
    simp only [BR, hζϑ y hy]
  have hFRT : ∀ y ∈ KA, ∀ i, hd y ⬝ᵥ FR (ϑ y) i = 0 := by
    intro y hy i
    have := congrFun ((hFR (ϑ y) (hϑK hy)).2 i) 0
    rw [hBRϑ y hy] at this
    exact this
  have hFRA : ∀ y ∈ KA, ∀ i, (AR y).mulVec (FR (ϑ y) i) = 0 := by
    intro y hy i
    funext j
    have := congrFun ((hFR (ϑ y) (hϑK hy)).2 i) j.succ
    rw [hBRϑ y hy] at this
    exact this
  let SR : (Fin 2 → ℝ) → Fin (n - 1 - ℓ) → (Fin (n - 1) → ℝ) := fun y i =>
    if h : (i : ℕ) = 0 then hd y else FR (ϑ y) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
  have hSRdef : ∀ y (i : Fin (n - 1 - ℓ)), SR y i =
      if h : (i : ℕ) = 0 then hd y else FR (ϑ y) ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ :=
    fun y i => rfl
  have hSRc : ContinuousOn SR KA := by
    refine continuousOn_pi.2 fun i => ?_
    by_cases h : (i : ℕ) = 0
    · simp only [hSRdef, h, ↓reduceDIte]
      exact hhdc
    · simp only [hSRdef, h, ↓reduceDIte]
      exact (continuousOn_pi.1 hFRc _).comp hϑc.continuousOn hϑK
  have hSRA : ∀ y ∈ KA, ∀ i, (AR y).mulVec (SR y i) = 0 := by
    intro y hy i
    by_cases h : (i : ℕ) = 0
    · simp only [hSRdef, h, ↓reduceDIte]
      exact hARhd y hy
    · simp only [hSRdef, h, ↓reduceDIte]
      exact hFRA y hy _
  have hindR : ∀ y ∈ KA, LinearIndependent ℝ
      (Fin.cons (rad y) (SR y) : Fin (n - 1 - ℓ + 1) → Fin (n - 1) → ℝ) := fun y hy =>
    linearIndependent_finCons_of_kernel_and_orthogonal (m' := n - 1 - ℓ - 1) (by omega) (AR y) (rad y) (hd y) (FR (ϑ y)) (SR y)
      (hSRdef y) (hARrad y hy) (hARhd y hy) (hFRA y hy) (hhdne y hy) (hFRT y hy)
      (hFR (ϑ y) (hϑK hy)).1
  clear_value SR BR
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 :=
    hrmq.le.trans (pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2)
  let Sg : (Fin (D.chart q hq).k → ℝ) → M := fun w =>
    D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w))
  have hSgs : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 →
      ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I ∞ Sg w := by
    intro w hw
    have hsp : ContMDiffAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        ((D.chart q hq).sphereParam ε) w :=
      contMDiffAt_iff_contDiffAt.2 ((D.chart q hq).contDiffAt_sphereParam ε hw)
    have hχq : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ (D.chart q hq).χ ((D.chart q hq).sphereParam ε w) :=
      (D.chart q hq).contMDiffAt_chart
        ((D.chart q hq).mem_ball_of_le ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq hw))
    exact ((D.contMDiff_flow (f q - ε - c)).contMDiffAt).comp w (hχq.comp w hsp)
  have hFT := D.flow_level_transport hf (c' := c) (c := f q - ε) hac hc₂.le
    (by linarith only [hqab.2, hε]) hUL
  have hSgf : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → f (Sg w) = c := fun w hw =>
    (hFT.1 _ ((D.chart q hq).f_chart_of_mem_leftModelSphere hRq
      ((D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw))).1
  have hflow1 : ∀ x, D.flow (c - (f q - ε)) (D.flow (f q - ε - c) x) = x := fun x => by
    rw [← D.flow_add, show f q - ε - c + (c - (f q - ε)) = 0 by ring, D.flow_zero]
  have hflow2 : ∀ x, D.flow (f q - ε - c) (D.flow (c - (f q - ε)) x) = x := fun x => by
    rw [← D.flow_add, show c - (f q - ε) + (f q - ε - c) = 0 by ring, D.flow_zero]
  have hSgSL : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → Sg w ∈ D.leftSphere q hq ε c := by
    intro w hw
    rw [D.mem_leftSphere_iff, hflow1]
    exact ⟨_, (D.chart q hq).sphereParam_mem_leftModelSphere hε.le hw, rfl⟩
  have hSgLC : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → D.leftCoord q hq ε (Sg w) = 0 :=
    fun w hw => ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hc₂.le hUL (hSgf w hw)).1
      (hSgSL w hw)).1
  let Lq : M → EuclideanSpace ℝ (Fin (D.chart q hq).k) := fun z =>
    ModelField.negPartL (D.chart q hq).hk ((D.chart q hq).χ.symm (D.flow (c - (f q - ε)) z))
  have hLqSg : ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 →
      Lq (Sg w) = (Real.sqrt (2 * ε) / ‖(D.chart q hq).toE w‖) • (D.chart q hq).toE w := by
    intro w hw
    simp only [Lq, Sg, hflow1, ModelField.negPartL_apply]
    rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_sphereParam_le hε.le hRq hw))]
    exact (D.chart q hq).negPart_sphereParam ε w
  let OLq : Set M := D.flow (c - (f q - ε)) ⁻¹'
    ((D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R')
  have hOLqo : IsOpen OLq := (D.chart q hq).isOpen_image_ball.preimage (D.continuous_flow _)
  have hLqs : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) ∞ Lq OLq :=
    (ModelField.negPartL (D.chart q hq).hk).contMDiff.comp_contMDiffOn
      ((D.chart q hq).hχsymm.comp (D.contMDiff_flow _).contMDiffOn fun x hx => hx)
  have hSLOLq : ∀ x ∈ D.leftSphere q hq ε c, x ∈ OLq := by
    intro x hx
    rw [D.mem_leftSphere_iff] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨z, (D.chart q hq).mem_ball_of_le
      ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq hz), hzx⟩
  have hLqinv : ∀ x ∈ D.leftSphere q hq ε c,
      (EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) (Lq x) ≠ 0 ∧
        Sg ((EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ) (Lq x)) = x := by
    intro x hx
    rw [D.mem_leftSphere_iff] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hzs : z ∈ (D.chart q hq).χ.source := (D.chart q hq).hsrc _
      ((D.chart q hq).morseNorm_le_R_of_mem_leftModelSphere hRq hz)
    have hL : Lq x = negPart (D.chart q hq).hk z := by
      simp only [Lq, ModelField.negPartL_apply]
      rw [← hzx, (D.chart q hq).χ.left_inv hzs]
    obtain ⟨h1, h2⟩ := (D.chart q hq).sphereParam_of_mem hε hz
    refine ⟨by rw [hL]; exact h1, ?_⟩
    simp only [Sg]
    rw [hL, h2, hzx, hflow2]
  clear_value Lq
  have hSLi : ∀ y ∈ KD, LinearIndependent ℝ (SL y) := fun y hy => by
    have h := (hindL y hy).comp Fin.succ (Fin.succ_injective _)
    simpa using h
  have hkerSL : ∀ y ∈ KD, ∀ c' : Fin (n - 1) → ℝ, (AL y).mulVec c' = 0 →
      c' ∈ Submodule.span ℝ (Set.range (SL y)) := by
    intro y hy c' hc'
    have hle : Submodule.span ℝ (Set.range (SL y)) ≤ LinearMap.ker (Matrix.mulVecLin (AL y)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hSLA y hy i
    have hker : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (AL y))) = ℓ := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (AL y))
      have htop : LinearMap.range (Matrix.mulVecLin (AL y)) = ⊤ :=
        LinearMap.range_eq_top.2 (hALs y hy)
      rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card (hSLi y hy), Fintype.card_fin, hker])
    rw [heq]
    exact hc'
  let FV : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) := fun y =>
    Fintype.linearCombination ℝ (E y)
  have hFV : ∀ y c', FV y c' = frameVec E y c' := fun y c' => by
    simp only [FV, Fintype.linearCombination_apply, frameVec]
  clear_value FV
  have hconst : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : M → F) (C : F)
      (w : Fin (D.chart q hq).k → ℝ), MDifferentiableAt I 𝓘(ℝ, F) G (Sg w) →
      MDifferentiableAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w →
      (∀ᶠ w' in 𝓝 w, G (Sg w') = C) → ∀ u,
      mfderiv I 𝓘(ℝ, F) G (Sg w) (mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w u) = 0 := by
    intro F _ _ G C w hG hS hC u
    have h2 := hG.hasMFDerivAt.comp w hS.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, F) (G ∘ Sg) w 0 := by
      have : HasMFDerivAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) 𝓘(ℝ, F) (fun _ => C) w 0 :=
        hasMFDerivAt_const _ _
      exact this.congr_of_eventuallyEq (hC.mono fun t ht => ht)
    have h4 := h2.mfderiv.symm.trans h3.mfderiv
    exact congrArg (fun L => L u) h4
  let eqv := EuclideanSpace.equiv (Fin (D.chart q hq).k) ℝ
  have hinner : ∀ u u' : Fin (D.chart q hq).k → ℝ, inner ℝ (eqv.symm u) (eqv.symm u') = u ⬝ᵥ u' := by
    intro u u'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_comm]
    rfl
  have hU7 : ∀ y ∈ KD, ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → Sg w = Wd.ψ y →
      ∃ u : Fin ℓ → (Fin (D.chart q hq).k → ℝ), (∀ j, w ⬝ᵥ u j = 0) ∧ LinearIndependent ℝ u ∧
        (∀ j, mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w (u j) = frameVec E y (SL y j)) ∧
        (∀ j, dG _ Lq (Wd.ψ y) (frameVec E y (SL y j)) =
          (Real.sqrt (2 * ε) / ‖eqv.symm w‖) • eqv.symm (u j)) := by
    intro y hy w hw hSgw
    have hxSL : Wd.ψ y ∈ D.leftSphere q hq ε c := hKDSL y hy
    have hSgd : MDifferentiableAt 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w :=
      (hSgs w hw).mdifferentiableAt (by simp)
    have hLqd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart q hq).k)) Lq (Sg w) := by
      rw [hSgw]
      exact (hLqs.contMDiffAt (hOLqo.mem_nhds (hSLOLq _ hxSL))).mdifferentiableAt (by simp)
    have hnhds : ∀ᶠ w' in 𝓝 w, w' ≠ 0 := isOpen_ne.mem_nhds hw
    let dSg : (Fin (D.chart q hq).k → ℝ) →L[ℝ] (Fin n → ℝ) :=
      mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w
    have hew : eqv.symm w ≠ 0 := (D.chart q hq).toE_ne_zero hw
    have hnw : ‖eqv.symm w‖ ≠ 0 := norm_ne_zero_iff.2 hew
    have hnd : DifferentiableAt ℝ (fun w' : Fin (D.chart q hq).k → ℝ => ‖eqv.symm w'‖) w :=
      (eqv.symm.differentiableAt).norm ℝ hew
    have hgd : DifferentiableAt ℝ
        (fun w' : Fin (D.chart q hq).k → ℝ => Real.sqrt (2 * ε) * ‖eqv.symm w'‖⁻¹) w :=
      (hnd.fun_inv hnw).const_mul _
    let g : (Fin (D.chart q hq).k → ℝ) → ℝ := fun w' => Real.sqrt (2 * ε) * ‖eqv.symm w'‖⁻¹
    let N : (Fin (D.chart q hq).k → ℝ) → EuclideanSpace ℝ (Fin (D.chart q hq).k) :=
      fun w' => g w' • eqv.symm w'
    have hNd : HasFDerivAt N (g w • (eqv.symm : (Fin (D.chart q hq).k → ℝ) →L[ℝ] _) +
        (fderiv ℝ g w).smulRight (eqv.symm w)) w :=
      hgd.hasFDerivAt.smul eqv.symm.hasFDerivAt
    have hsq : ∀ w' : Fin (D.chart q hq).k → ℝ, w' ≠ 0 → ‖N w'‖ ^ 2 = 2 * ε := by
      intro w' hw'
      have hn' : ‖eqv.symm w'‖ ≠ 0 := norm_ne_zero_iff.2 ((D.chart q hq).toE_ne_zero hw')
      simp only [N, g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt (mul_pos two_pos hε).le]
      field_simp
    have hD : ∀ u, w ⬝ᵥ u = 0 → fderiv ℝ N w u = g w • eqv.symm u := by
      intro u hu
      have h1 := hNd.norm_sq
      have h2 : HasFDerivAt (fun w' => ‖N w'‖ ^ 2) (0 : (Fin (D.chart q hq).k → ℝ) →L[ℝ] ℝ) w :=
        (hasFDerivAt_const (2 * ε) w).congr_of_eventuallyEq (hnhds.mono fun w' hw' => hsq w' hw')
      have h3 := congrArg (fun L : (Fin (D.chart q hq).k → ℝ) →L[ℝ] ℝ => L u) (h1.unique h2)
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        zero_apply, two_smul, ContinuousLinearEquiv.coe_coe] at h3
      rw [hNd.fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe]
      have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
      have hg0 : g w ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos two_pos hε)) (inv_ne_zero hnw)
      have h4 : g w * (g w * (w ⬝ᵥ u) + fderiv ℝ g w u * (w ⬝ᵥ w)) = 0 := by
        have h5 : inner ℝ (N w) (g w • eqv.symm u + fderiv ℝ g w u • eqv.symm w) =
            g w * (g w * (w ⬝ᵥ u) + fderiv ℝ g w u * (w ⬝ᵥ w)) := by
          simp only [N, inner_add_right, inner_smul_left, inner_smul_right, hinner,
            RCLike.conj_to_real]
          ring
        rw [← h5]
        linarith only [h3]
      rw [hu, mul_zero, zero_add] at h4
      have hβ : fderiv ℝ g w u = 0 := by
        rcases mul_eq_zero.1 h4 with h | h
        · exact absurd h hg0
        · rcases mul_eq_zero.1 h with h | h
          · exact h
          · exact absurd h hww
      rw [hβ, zero_smul, add_zero]
    have hLqSgN : Lq ∘ Sg =ᶠ[𝓝 w] N := hnhds.mono fun w' hw' => by
      change Lq (Sg w') = N w'
      rw [hLqSg w' hw', div_eq_mul_inv]
      rfl
    have hchain : ∀ u, dG _ Lq (Sg w) (dSg u) = fderiv ℝ N w u := by
      intro u
      have hA := (hLqd.hasMFDerivAt.comp w hSgd.hasMFDerivAt).mfderiv
      have hB := ((hasMFDerivAt_iff_hasFDerivAt.2 hNd).congr_of_eventuallyEq hLqSgN).mfderiv
      rw [hNd.fderiv]
      exact congrArg (fun L => L u) (hA.symm.trans hB)
    have hdSgf : ∀ u, mfderiv I 𝓘(ℝ, ℝ) f (Sg w) (dSg u) = 0 :=
      hconst f c w (hf.mdifferentiableAt (by simp)) hSgd (hnhds.mono fun w' hw' => hSgf w' hw')
    have hLCd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (Sg w) := by rw [hSgw]; exact hLCd y hy
    have hdSgL : ∀ u, dG _ (D.leftCoord q hq ε) (Sg w) (dSg u) = 0 :=
      hconst (D.leftCoord q hq ε) 0 w hLCd' hSgd (hnhds.mono fun w' hw' => hSgLC w' hw')
    let v : Fin ℓ → (Fin n → ℝ) := fun j => frameVec E y (SL y j)
    have hdSgsp : ∀ u, dSg u ∈ Submodule.span ℝ (Set.range v) := by
      intro u
      obtain ⟨c', hc'⟩ := hcoef y (hKDh hy) (dSg u) (by rw [← hSgw]; exact hdSgf u)
      have hA : (AL y).mulVec c' = 0 := by
        rw [← hkerA, hc', ← hSgw]
        exact hdSgL u
      have h1 := Submodule.mem_map_of_mem (f := FV y) (hkerSL y hy c' hA)
      rw [Submodule.map_span, ← Set.range_comp, hFV] at h1
      have hv : (FV y) ∘ (SL y) = v := funext fun j => hFV y _
      rw [hv] at h1
      rw [← hc']
      exact h1
    let φw : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u => w ⬝ᵥ u
        map_add' := dotProduct_add _
        map_smul' := fun t u => by simp [dotProduct_smul] }
    have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
    have hperp : Module.finrank ℝ (LinearMap.ker φw) = ℓ := by
      have h := LinearMap.finrank_range_add_finrank_ker φw
      have htop : LinearMap.range φw = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro r
        refine ⟨(r / (w ⬝ᵥ w)) • w, ?_⟩
        change w ⬝ᵥ ((r / (w ⬝ᵥ w)) • w) = r
        rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hww]
      rw [htop, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    have hvi : LinearIndependent ℝ v := by
      have hker : LinearMap.ker (FV y) = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro c' hc'
        have := hfvinj y (hKDh hy) c' 0 (by rw [← hFV, ← hFV, hc', map_zero])
        exact this
      have h := (hSLi y hy).map' (FV y) hker
      have hv : (FV y) ∘ (SL y) = v := funext fun j => hFV y _
      rwa [hv] at h
    have hVr : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = ℓ := by
      rw [finrank_span_eq_card hvi, Fintype.card_fin]
    let gm : LinearMap.ker φw →ₗ[ℝ] Submodule.span ℝ (Set.range v) :=
      LinearMap.codRestrict _ ((dSg : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] (Fin n → ℝ)).domRestrict
        (LinearMap.ker φw)) fun u => hdSgsp u
    have hgm : Function.Injective gm := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 : dSg u = 0 := congrArg Subtype.val hu
      have h2 := hchain u
      rw [h1, map_zero, hD u u.2] at h2
      have h3 : eqv.symm u = 0 := by
        rcases smul_eq_zero.1 h2.symm with h | h
        · exact absurd h (mul_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos two_pos hε)) (inv_ne_zero hnw))
        · exact h
      exact Subtype.ext (eqv.symm.map_eq_zero_iff.1 h3)
    have hgs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hperp, hVr])).1 hgm
    choose uu huu using fun j => hgs ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    have hdu : ∀ j, dSg (uu j) = v j := fun j => congrArg Subtype.val (huu j)
    refine ⟨fun j => (uu j : Fin (D.chart q hq).k → ℝ), fun j => (uu j).2, ?_, hdu, fun j => ?_⟩
    · apply LinearIndependent.of_comp (dSg : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] (Fin n → ℝ))
      have h : (dSg : (Fin (D.chart q hq).k → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘
          (fun j => (uu j : Fin (D.chart q hq).k → ℝ)) = v := funext fun j => hdu j
      rw [h]
      exact hvi
    · have h := hchain (uu j)
      rw [hdu j, hD _ (uu j).2, hSgw] at h
      rw [h, div_eq_mul_inv]
  let ALq := Arow (D.chart q hq).k Lq
  have hALqc : ContinuousOn ALq KD :=
    hArowc _ _ OLq hOLqo hLqs KD hKDh fun y hy => hSLOLq _ (hKDSL y hy)
  let Umat : (Fin (D.chart q hq).k → ℝ) → (Fin ℓ → Fin (D.chart q hq).k → ℝ) →
      Matrix (Fin (D.chart q hq).k) (Fin (D.chart q hq).k) ℝ := fun w u =>
    Matrix.of fun i j => if h : (j : ℕ) = 0 then w i else u ⟨(j : ℕ) - 1, by omega⟩ i
  let Omat : (Fin 2 → ℝ) → Matrix (Fin (D.chart q hq).k) (Fin (D.chart q hq).k) ℝ := fun y =>
    Matrix.of fun i j => if h : (j : ℕ) = 0 then Lq (Wd.ψ y) i else
      (ALq y).mulVec (SL y ⟨(j : ℕ) - 1, by omega⟩) i
  have hUdet : ∀ (w : Fin (D.chart q hq).k → ℝ) (u : Fin ℓ → Fin (D.chart q hq).k → ℝ),
      w ≠ 0 → (∀ j, w ⬝ᵥ u j = 0) → LinearIndependent ℝ u → (Umat w u).det ≠ 0 := by
    intro w u hw hwu hu
    have hcols : LinearIndependent ℝ (Umat w u).col :=
      linearIndependent_of_orthogonal_cons (m' := ℓ) hkq w u (Umat w u).col (fun i => by
        funext k
        by_cases h : (i : ℕ) = 0 <;> simp [Umat, h]) hw hwu hu
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hcols)
      |>.ne_zero
  have hOU : ∀ y ∈ KD, ∀ w : Fin (D.chart q hq).k → ℝ, w ≠ 0 → Sg w = Wd.ψ y →
      ∃ u : Fin ℓ → (Fin (D.chart q hq).k → ℝ), (∀ j, w ⬝ᵥ u j = 0) ∧ LinearIndependent ℝ u ∧
        (∀ j, mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w (u j) = frameVec E y (SL y j)) ∧
        Omat y = (Real.sqrt (2 * ε) / ‖eqv.symm w‖) • Umat w u := by
    intro y hy w hw hSgw
    obtain ⟨u, hwu, hu, hdu, hdL⟩ := hU7 y hy w hw hSgw
    refine ⟨u, hwu, hu, hdu, ?_⟩
    ext i j
    simp only [Omat, Umat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, ↓reduceDIte]
      rw [← hSgw, hLqSg w hw]
      rfl
    · simp only [hj, ↓reduceDIte]
      rw [← hArow, hdL]
      rfl
  have hOdet : ∀ y ∈ KD, (Omat y).det ≠ 0 := by
    intro y hy
    obtain ⟨hw0, hSgw⟩ := hLqinv _ (hKDSL y hy)
    obtain ⟨u, hwu, hu, -, hO⟩ := hOU y hy _ hw0 hSgw
    rw [hO, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ (div_ne_zero (Real.sqrt_ne_zero'.2 (mul_pos two_pos hε))
      (norm_ne_zero_iff.2 ((D.chart q hq).toE_ne_zero hw0)))) (hUdet _ _ hw0 hwu hu)
  have hOc : ContinuousOn (fun y => (Omat y).det) KD := by
    have hLqψ : ContinuousOn (fun y => Lq (Wd.ψ y)) KD :=
      hLqs.continuousOn.comp (hψc.mono hKDh) fun y hy => hSLOLq _ (hKDSL y hy)
    have hmv : ∀ j : Fin ℓ, ContinuousOn (fun y => (ALq y).mulVec (SL y j)) KD := by
      intro j
      refine continuousOn_pi.2 fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum _ fun k _ =>
        (continuousOn_pi.1 (continuousOn_pi.1 hALqc i) k).mul
          (continuousOn_pi.1 (continuousOn_pi.1 hSLc j) k)
    refine (continuous_id.matrix_det).comp_continuousOn ?_
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    by_cases hj : (j : ℕ) = 0
    · simp only [Matrix.of_apply, hj, ↓reduceDIte]
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (D.chart q hq).k) →L[ℝ] ℝ).continuous
        |>.comp_continuousOn hLqψ
    · simp only [Matrix.of_apply, hj, ↓reduceDIte]
      exact (continuous_apply i).comp_continuousOn (hmv _)
  have hy₁KD : (![-1, 0] : Fin 2 → ℝ) ∈ KD := (hKDmem _).2 ⟨by norm_num, rfl⟩
  have hy₂KD : (![1, 0] : Fin 2 → ℝ) ∈ KD := (hKDmem _).2 ⟨by norm_num, rfl⟩
  have hOsgn : SignType.sign (Omat ![-1, 0]).det = SignType.sign (Omat ![1, 0]).det := by
    have hmaps : ∀ t ∈ Icc (-1 : ℝ) 1, (![t, 0] : Fin 2 → ℝ) ∈ KD := fun t ht =>
      (hKDmem _).2 ⟨(sq_le_one_iff_abs_le_one _).2 (abs_le.2 ht), rfl⟩
    have hct : Continuous (fun t : ℝ => (![t, 0] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_id
      · exact continuous_const
    exact sign_eq_of_continuousOn_nonzero (fun t => (Omat ![t, 0]).det) (-1) 1 (by norm_num)
      (hOc.comp hct.continuousOn hmaps) fun t ht => hOdet _ (hmaps t ht)
  let Qm : (Fin 2 → ℝ) → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun y =>
    Matrix.of fun a b => (AR y).mulVec (SL y b) (Fin.cast hkp.symm a)
  have hlin : ∀ (φ : (Fin (D.chart q hq).k → ℝ) →L[ℝ] ℝ) (v' : Fin (D.chart q hq).k → ℝ),
      ∑ k, φ (Pi.single k 1) * v' k = φ v' := by
    intro φ v'
    conv_rhs => rw [← Finset.univ_sum_single v']
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Pi.single k (v' k) : Fin (D.chart q hq).k → ℝ) = v' k • Pi.single k 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], φ.map_smul, smul_eq_mul, mul_comm]
  have hcorner : ∀ (y : Fin 2 → ℝ) (w : Fin (D.chart q hq).k → ℝ), y ∈ KD → y ∈ KA →
      w ∈ D.sardZeros p hq ε c hp → Sg w = Wd.ψ y →
      SignType.sign (Omat y).det *
        SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w).det =
        SignType.sign (Qm y).det := by
    intro y w hyD hyA hwZ hSgw
    obtain ⟨⟨hw0, hland⟩, -, hzero⟩ := hwZ
    have hw0' : w ≠ 0 := hw0
    obtain ⟨u, hwu, hu, hdu, hO⟩ := hOU y hyD w hw0' hSgw
    have hland' : D.landing p hq ε c ε w ∈ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' :=
      (D.chart p hp).image_lt_subset_image_ball (D.chart p hp).hRR'.le hland
    let X : (Fin (D.chart q hq).k → ℝ) → (Fin n → ℝ) :=
      fun w => (D.chart p hp).χ.symm (D.landing p hq ε c ε w)
    have hXd : DifferentiableAt ℝ X w := by
      have c3 := ((D.contMDiff_flow (c - (f p + ε))).contMDiffAt).comp w (hSgs w hw0')
      have c4 := ((D.chart p hp).contMDiffAt_symm hland').comp w c3
      exact (contMDiffAt_iff_contDiffAt.1 c4).differentiableAt (by simp)
    have hv0 : posPart (D.chart p hp).hk (X w) ≠ 0 := by
      apply ModelField.posPart_ne_zero_of_lt_nf (D.chart p hp).hk (c := f p)
      have hland2 : D.landing p hq ε c ε w ∈
          (D.chart p hp).χ '' {y | morseNorm n y ≤ (D.chart p hp).R} :=
        image_mono (fun y (hy : morseNorm n y < (D.chart p hp).R) => le_of_lt hy) hland
      rw [← (D.chart p hp).f_eq_nf_symm hland2,
        GradientLikeStrip.f_landing hp hf hε hε hRq hc₁.le hc₂.le hU hw0']
      linarith only [hε]
    have hn0 : negPart (D.chart p hp).hk (X w) = 0 :=
      (ModelField.scaledNegativePart_eq_zero_iff (D.chart p hp).hk hv0).1 hzero
    have hS : HasFDerivAt (D.sardMap p hq ε c ε hp)
        (‖posPart (D.chart p hp).hk (X w)‖ •
          ((ModelField.negPartL (D.chart p hp).hk).comp (fderiv ℝ X w))) w := by
      have h1 := (ModelField.hasFDerivAt_scaledNegativePart (D.chart p hp).hk hv0).comp w hXd.hasFDerivAt
      refine h1.congr_fderiv ?_
      ext1 v'
      simp [ModelField.scaledNegativePartDeriv_apply, hn0]
    have hSray : fderiv ℝ (D.sardMap p hq ε c ε hp) w w = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => D.sardMap p hq ε c ε hp (t • w))
          (fderiv ℝ (D.sardMap p hq ε c ε hp) w w) 1 := by
        have h2 : HasDerivAt (fun t : ℝ => t • w) w 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
        have h3 : HasFDerivAt (D.sardMap p hq ε c ε hp) (fderiv ℝ (D.sardMap p hq ε c ε hp) w)
            ((1 : ℝ) • w) := by
          rw [one_smul]; exact hS.differentiableAt.hasFDerivAt
        exact h3.comp_hasDerivAt (1 : ℝ) h2
      have h4 : HasDerivAt (fun t : ℝ => D.sardMap p hq ε c ε hp (t • w)) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (D.sardMap p hq ε c ε hp w)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
        change ModelField.scaledNegativePart _ ((D.chart p hp).χ.symm (D.landing p hq ε c ε (t • w))) =
          ModelField.scaledNegativePart _ ((D.chart p hp).χ.symm (D.landing p hq ε c ε w))
        rw [D.landing_smul p hq ε c ε ht hw0']
      exact h1.unique h4
    have hRCd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (Sg w) := by rw [hSgw]; exact hRCd y hyA
    have hnhds : ∀ᶠ w' in 𝓝 w, w' ≠ 0 := isOpen_ne.mem_nhds hw0'
    have hRCSg : HasFDerivAt (fun w' => D.rightCoord p hp ε (Sg w'))
        ((ModelField.negPartL (D.chart p hp).hk).comp (fderiv ℝ X w)) w := by
      refine ((ModelField.negPartL _).hasFDerivAt.comp w hXd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with w' hw'
      change negPart (D.chart p hp).hk ((D.chart p hp).χ.symm
        (D.flow (f (Sg w') - (f p + ε)) (Sg w'))) = _
      rw [hSgf w' hw']
      rfl
    have hRCchain : ∀ v', dG _ (D.rightCoord p hp ε) (Wd.ψ y)
        (mfderiv 𝓘(ℝ, Fin (D.chart q hq).k → ℝ) I Sg w v') =
        (ModelField.negPartL (D.chart p hp).hk) (fderiv ℝ X w v') := by
      intro v'
      have hA := (hRCd'.hasMFDerivAt.comp w
        ((hSgs w hw0').mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have hB := (hasMFDerivAt_iff_hasFDerivAt.2 hRCSg).mfderiv
      have := congrArg (fun L => L v') (hA.symm.trans hB)
      rw [← hSgw]
      exact this
    have hSu : ∀ j, fderiv ℝ (D.sardMap p hq ε c ε hp) w (u j) =
        ‖posPart (D.chart p hp).hk (X w)‖ •
          dG _ (D.rightCoord p hp ε) (Wd.ψ y) (frameVec E y (SL y j)) := by
      intro j
      have h1 := hRCchain (u j)
      rw [hdu j] at h1
      rw [hS.fderiv, h1]
      rfl
    have hκ : 0 < Real.sqrt (2 * ε) / ‖eqv.symm w‖ :=
      div_pos (Real.sqrt_pos.2 (mul_pos two_pos hε)) (norm_pos_iff.2 ((D.chart q hq).toE_ne_zero hw0'))
    rw [hO, Matrix.det_smul, sign_mul, sign_pow, sign_pos hκ, one_pow, one_mul, mul_comm,
      ← sign_mul, ← Matrix.det_mul]
    obtain ⟨SM, hSM⟩ : ∃ M, M = SardData.matrix (D.sardMap p hq ε c ε hp) w := ⟨_, rfl⟩
    rw [← hSM]
    have hProw : ∀ i j : Fin (D.chart q hq).k, (SM * Umat w u) i j =
        if (i : ℕ) = 0 then w ⬝ᵥ (fun k => Umat w u k j) else
          if h : (i : ℕ) - 1 < (D.chart p hp).k then
            fderiv ℝ (D.sardMap p hq ε c ε hp) w (fun k => Umat w u k j) ⟨(i : ℕ) - 1, h⟩ else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hi : (i : ℕ) = 0
      · simp only [hSM, SardData.matrix, Matrix.of_apply, hi, ↓reduceIte, dotProduct]
      · by_cases h2 : (i : ℕ) - 1 < (D.chart p hp).k
        · simp only [hSM, SardData.matrix, Matrix.of_apply, hi, ↓reduceIte, h2, ↓reduceDIte]
          exact hlin ((EuclideanSpace.proj (⟨(i : ℕ) - 1, h2⟩ : Fin (D.chart p hp).k)).comp
            (fderiv ℝ (D.sardMap p hq ε c ε hp) w)) _
        · simp only [hSM, SardData.matrix, Matrix.of_apply, hi, ↓reduceIte, h2, ↓reduceDIte,
            zero_mul, Finset.sum_const_zero]
    have hcol0 : ∀ j : Fin (D.chart q hq).k, (j : ℕ) = 0 → (fun k => Umat w u k j) = w := by
      intro j hj
      funext k
      simp only [Umat, Matrix.of_apply, hj, ↓reduceDIte]
    have hcols : ∀ j : Fin (D.chart q hq).k, ∀ b : Fin ℓ, (j : ℕ) = b + 1 →
        (fun k => Umat w u k j) = u b := by
      intro j b hj
      funext k
      have hj0 : (j : ℕ) ≠ 0 := by omega
      simp only [Umat, Matrix.of_apply, hj0, ↓reduceDIte]
      have hb : (⟨(j : ℕ) - 1, by omega⟩ : Fin ℓ) = b := Fin.ext (Nat.sub_eq_of_eq_add hj)
      rw [hb]
    let e : Fin (D.chart q hq).k ≃ Fin (ℓ + 1) := finCongr hkq
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hzero_col : ∀ i : Fin ℓ, (SM * Umat w u).submatrix e.symm e.symm i.succ 0 = 0 := by
      intro i
      simp only [Matrix.submatrix_apply]
      rw [hProw]
      have h1 : ((e.symm i.succ : Fin (D.chart q hq).k) : ℕ) = i + 1 := by simp [e]
      have h2 : ((e.symm 0 : Fin (D.chart q hq).k) : ℕ) = 0 := by simp [e]
      have h3 : (i : ℕ) + 1 - 1 < (D.chart p hp).k := by omega
      simp only [h1, Nat.add_one_ne_zero, ↓reduceIte]
      rw [dite_eq_left (by omega), hcol0 _ h2, hSray]
      rfl
    simp only [hzero_col, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h00 : (SM * Umat w u).submatrix e.symm e.symm 0 0 = w ⬝ᵥ w := by
      simp only [Matrix.submatrix_apply]
      rw [hProw]
      have h2 : ((e.symm 0 : Fin (D.chart q hq).k) : ℕ) = 0 := by simp [e]
      simp only [h2, ↓reduceIte]
      rw [hcol0 _ h2]
    have hsub : ((SM * Umat w u).submatrix e.symm e.symm).submatrix (Fin.succAbove 0) Fin.succ =
        ‖posPart (D.chart p hp).hk (X w)‖ • Qm y := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.smul_apply, smul_eq_mul]
      rw [hProw]
      have h1 : ((e.symm a.succ : Fin (D.chart q hq).k) : ℕ) = a + 1 := by simp [e]
      have h2 : ((e.symm b.succ : Fin (D.chart q hq).k) : ℕ) = b + 1 := by simp [e]
      simp only [h1, Nat.add_one_ne_zero, ↓reduceIte]
      rw [dite_eq_left (by omega), hcols _ b h2, hSu b]
      have h4 : (⟨(a : ℕ) + 1 - 1, by omega⟩ : Fin (D.chart p hp).k) = Fin.cast hkp.symm a :=
        Fin.ext (by simp)
      simp only [h4]
      change ‖_‖ * _ = ‖_‖ * (AR y).mulVec (SL y b) (Fin.cast hkp.symm a)
      rw [← hArow]
      rfl
    have hww : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
      (Ne.symm fun h => hw0' (dotProduct_self_eq_zero.1 h))
    rw [h00, hsub, Matrix.det_smul, Fintype.card_fin, Fin.val_zero, pow_zero, one_mul, sign_mul,
      sign_mul, sign_pow, sign_pos hww, sign_pos (norm_pos_iff.2 hv0), one_pow, one_mul, one_mul]
  have hSRi : ∀ y ∈ KA, LinearIndependent ℝ (SR y) := fun y hy => by
    have h := (hindR y hy).comp Fin.succ (Fin.succ_injective _)
    simpa using h
  have hkerSR : ∀ y ∈ KA, ∀ c' : Fin (n - 1) → ℝ, (AR y).mulVec c' = 0 →
      c' ∈ Submodule.span ℝ (Set.range (SR y)) := by
    intro y hy c' hc'
    have hle : Submodule.span ℝ (Set.range (SR y)) ≤ LinearMap.ker (Matrix.mulVecLin (AR y)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hSRA y hy i
    have hker : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (AR y))) = n - 1 - ℓ := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (AR y))
      have htop : LinearMap.range (Matrix.mulVecLin (AR y)) = ⊤ :=
        LinearMap.range_eq_top.2 (hARs y hy)
      rw [htop, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    have heq := Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card (hSRi y hy), Fintype.card_fin, hker])
    rw [heq]
    exact hc'
  let Nmat : (Fin 2 → ℝ) → Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun y =>
    Matrix.of fun a k => if h : (a : ℕ) < ℓ then AR y (Fin.cast hkp.symm ⟨a, h⟩) k else
      SR y ⟨(a : ℕ) - ℓ, by omega⟩ k
  have hNdet : ∀ y ∈ KA, (Nmat y).det ≠ 0 := by
    intro y hy h0
    obtain ⟨c', hc0, hc'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hc0
    have hA : (AR y).mulVec c' = 0 := by
      funext a
      have := congrFun hc' ⟨a, by have := a.isLt; omega⟩
      have ha : (a : ℕ) < ℓ := by have := a.isLt; omega
      simp only [Matrix.mulVec, Nmat, dotProduct, Matrix.of_apply, ha, ↓reduceDIte, Fin.cast_mk,
        Fin.eta, Pi.zero_apply] at this
      exact this
    have hB : ∀ b, SR y b ⬝ᵥ c' = 0 := by
      intro b
      have := congrFun hc' ⟨ℓ + b, by have := b.isLt; omega⟩
      have hb : ¬ (ℓ + (b : ℕ) < ℓ) := by omega
      simp only [Matrix.mulVec, Nmat, dotProduct, Matrix.of_apply, hb, ↓reduceDIte,
        Nat.add_sub_cancel_left, Fin.eta, Pi.zero_apply] at this
      exact this
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hkerSR y hy c' hA)
    have hcc : c' ⬝ᵥ c' = 0 := by
      conv_lhs => arg 1; rw [← hβ]
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun b _ => by rw [smul_dotProduct, hB b, smul_zero]
    exact dotProduct_self_eq_zero.1 hcc
  have hNc : ContinuousOn (fun y => (Nmat y).det) KA := by
    refine (continuous_id.matrix_det).comp_continuousOn ?_
    refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun k => ?_
    by_cases ha : (a : ℕ) < ℓ
    · simp only [Matrix.of_apply, ha, ↓reduceDIte]
      exact continuousOn_pi.1 (continuousOn_pi.1 hARc _) k
    · simp only [Matrix.of_apply, ha, ↓reduceDIte]
      exact continuousOn_pi.1 (continuousOn_pi.1 hSRc _) k
  have hy₁KA : (![-1, 0] : Fin 2 → ℝ) ∈ KA := by
    change (![-1, 0] : Fin 2 → ℝ) ∈ whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num
  have hy₂KA : (![1, 0] : Fin 2 → ℝ) ∈ KA := by
    change (![1, 0] : Fin 2 → ℝ) ∈ whitneyHalf ∩ {y | y 0 ^ 2 + y 1 ^ 2 = 1}
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num
  have hNsgn : SignType.sign (Nmat ![-1, 0]).det = SignType.sign (Nmat ![1, 0]).det := by
    have hmaps : ∀ t ∈ Icc (0 : ℝ) Real.pi, ζ (fun _ => t) ∈ KA :=
      fun t ht => @hζKA (fun _ => t) ((hKΘmem (fun _ => t)).2 ht)
    have hct : Continuous (fun t : ℝ => ζ (fun _ => t)) :=
      hζc.comp (continuous_pi fun _ => continuous_id)
    have h := sign_eq_of_continuousOn_nonzero (fun t => (Nmat (ζ (fun _ => t))).det) 0 Real.pi Real.pi_pos.le
      (hNc.comp hct.continuousOn hmaps) fun t ht => hNdet _ (hmaps t ht)
    have hz0 : ζ (fun _ => 0) = ![1, 0] := by
      rw [hζdef]; simp only [Real.cos_zero, Real.sin_zero]
    have hzπ : ζ (fun _ => Real.pi) = ![-1, 0] := by
      rw [hζdef]; simp only [Real.cos_pi, Real.sin_pi]
    rw [hz0, hzπ] at h
    exact h.symm
  have hC1 : ∀ y ∈ KD, y ∈ KA → SignType.sign (blockMat (SL y) (SR y)).det *
      SignType.sign (Nmat y).det = SignType.sign (Qm y).det := by
    intro y _ hyA
    exact sign_blockMat_mul_kernel_complement (by omega) hkp (AR y) (SL y) (SR y)
      (hSRi y hyA) (hSRA y hyA)
  have hcs₁ := hcorner ![-1, 0] w₁ hy₁KD hy₁KA hw₁ Wd.corner₁.symm
  have hcs₂ := hcorner ![1, 0] w₂ hy₂KD hy₂KA hw₂ Wd.corner₂.symm
  have hC₁ := hC1 ![-1, 0] hy₁KD hy₁KA
  have hC₂ := hC1 ![1, 0] hy₂KD hy₂KA
  have hs₁' : SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₁).det = 1 := by
    have h := hs₁
    unfold sardSign SardData.sign at h
    generalize SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₁).det = σ at h ⊢
    revert h
    cases σ <;> decide
  have hs₂' : SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₂).det = -1 := by
    have h := hs₂
    unfold sardSign SardData.sign at h
    generalize SignType.sign (SardData.matrix (D.sardMap p hq ε c ε hp) w₂).det = σ at h ⊢
    revert h
    cases σ <;> decide
  have hOne : SignType.sign (Omat ![-1, 0]).det ≠ 0 := by
    rw [Ne, sign_eq_zero_iff]; exact hOdet _ hy₁KD
  have hNne : SignType.sign (Nmat ![-1, 0]).det ≠ 0 := by
    rw [Ne, sign_eq_zero_iff]; exact hNdet _ hy₁KA
  have key : ∀ x₁ x₂ o nn : SignType, x₁ * nn = o * 1 → x₂ * nn = o * (-1) → o ≠ 0 → nn ≠ 0 →
      x₁ = -x₂ ∧ x₁ ≠ 0 := by decide
  rw [hs₁'] at hcs₁
  rw [hs₂', ← hOsgn] at hcs₂
  rw [← hNsgn] at hC₂
  obtain ⟨hsign, hne⟩ := key _ _ _ _ (hC₁.trans hcs₁.symm) (hC₂.trans hcs₂.symm) hOne hNne
  have hdetne : (blockMat (SL ![-1, 0]) (SR ![-1, 0])).det ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hne
    exact hne rfl
  refine ⟨T, SL, SR, ⟨hTc, hTi, hSLc, hSRc, fun y hy h1 => hindL y ⟨hy, h1⟩, fun y hy h1 => ?_,
    fun y hy h1 => hindR y ⟨hy, h1⟩, fun y hy h1 => ?_, hsign, hdetne⟩,
    hTv, fun y hy h1 i => (hkerA _ _ y _).2 (hSLA y ⟨hy, h1⟩ i),
    fun y hy h1 i => (hkerA _ _ y _).2 (hSRA y ⟨hy, h1⟩ i)⟩
  · simp only [hSLdef, ↓reduceDIte]
  · simp only [hSRdef, ↓reduceDIte]
    rfl

theorem levelFields_of_normalFrame (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} (Wd : D.WhitneyDisc c hp hq ε x₁ x₂)
    (Fr : (Fin 2 → ℝ) → Fin (n - 3) → (Fin n → ℝ))
    (hFc : ∀ j, ContinuousOn (fun y => (⟨Wd.ψ y, Fr y j⟩ : TangentBundle I M)) whitneyHalf)
    (hFf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (Fr y j) = 0)
    (hFr : ∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (id (Fr y j) : TangentSpace I (Wd.ψ y))))
    (hFA : ∀ y ∈ whitneyHalf, y 1 = 0 → ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (Wd.ψ y)
        (Fr y j) = 0)
    (hFB : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (n - 3), ℓ ≤ (j : ℕ) + 1 →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (Wd.ψ y)
        (Fr y j) = 0) :
    ∃ Ys : Fin (n - 3) → LevelField I f,
      (∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ y))) ∧
      (∀ y ∈ Wd.W, y 1 = 0 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0) ∧
      ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3),
        ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0 := by
  classical
  have _hidx : (D.chart p hp).k = ℓ ∧ 2 ≤ ℓ ∧ ℓ + 3 ≤ n := ⟨hkp, hℓ, hℓn⟩
  have hn3 : 3 ≤ n := by omega
  have hKW : whitneyHalf ⊆ Wd.W := Wd.half_subset
  have hK : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · change IsClosed ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1})
      exact (isClosed_le (f := fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) (by fun_prop)
        continuous_const).inter (isClosed_le (f := fun _ : Fin 2 → ℝ => (0 : ℝ))
        (g := fun y : Fin 2 → ℝ => y 1) continuous_const (by fun_prop))
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
      intro y hy
      obtain ⟨h1, h2⟩ := hy
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
      constructor
      · exact abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
      · exact abs_le.2 ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 0)]⟩
  have hKc : Convex ℝ whitneyHalf := by
    intro x hx y hy s t hs ht hst
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht' : t = 1 - s := by linarith
      subst ht'
      nlinarith [mul_nonneg hs ht, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  have hψK : ContinuousOn Wd.ψ whitneyHalf := Wd.smooth.continuousOn.mono hKW
  obtain ⟨hε, -, -, hrmp, hrmq, -, hU⟩ := hv
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hreg : ∀ y ∈ whitneyHalf, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) ≠ 0 := by
    intro y hy h0
    have hc : f (Wd.ψ y) = c := Wd.level y (hKW hy)
    have hu := D.unit (Wd.ψ y) (by
        simp only [mem_preimage, mem_Icc, hc]
        constructor <;> linarith [hfp.1, hfq.2])
      (fun x hx => hU (Wd.ψ y) ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩ x hx)
    rw [h0] at hu
    simp at hu
  obtain ⟨E, hEc, hE⟩ := exists_levelFrame_along (I := I) hf hK hKc hψK hreg
  have hEf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y j) = 0 :=
    fun y hy => (hE y hy).1
  have hEi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (E y) := fun y hy => (hE y hy).2
  have hEs : ∀ y ∈ whitneyHalf, ∀ v : TangentSpace I (Wd.ψ y),
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) v = 0 → v ∈ Submodule.span ℝ (Set.range (E y)) := by
    intro y hy v hv
    let Lc : (Fin n → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := Lc.toLinearMap
    have hle : Submodule.span ℝ (Set.range (E y)) ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact LinearMap.mem_ker.2 (hEf y hy k)
    have hL0 : L ≠ 0 := by
      intro h0
      apply hreg y hy
      have h1 : Lc = 0 :=
        ContinuousLinearMap.coe_injective (h0.trans ContinuousLinearMap.toLinearMap_zero.symm)
      exact h1
    have hr1 : Module.finrank ℝ (LinearMap.range L) = 1 := by
      have h1 : Module.finrank ℝ (LinearMap.range L) ≤ 1 :=
        (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le
      have h2 : Module.finrank ℝ (LinearMap.range L) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
        exact hL0
      omega
    have hker : Module.finrank ℝ (LinearMap.ker L) = n - 1 := by
      have := LinearMap.finrank_range_add_finrank_ker L
      rw [Module.finrank_fin_fun, hr1] at this
      omega
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range (E y))) = n - 1 := by
      rw [finrank_span_eq_card (hEi y hy), Fintype.card_fin]
    have heq := Submodule.eq_of_le_of_finrank_eq hle (hspan.trans hker.symm)
    have hv' : (show Fin n → ℝ from v) ∈ LinearMap.ker L := LinearMap.mem_ker.2 hv
    rw [← heq] at hv'
    exact hv'
  have hcoefF : ∀ j : Fin (n - 3), ∃ cf : (Fin 2 → ℝ) → Fin (n - 1) → ℝ,
      ContinuousOn cf whitneyHalf ∧ ∀ y ∈ whitneyHalf, ∑ k, cf y k • E y k = Fr y j := fun j =>
    exists_continuousOn_frameCoeff hψK hEc hEi (hFc j) (fun y hy => hEs y hy _ (hFf y hy j))
  choose cF hcFc hcFe using hcoefF
  have hdψc : ∀ i : Fin 2, ContinuousOn (fun y => (⟨Wd.ψ y,
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) : Fin n → ℝ)⟩ : TangentBundle I M))
      whitneyHalf := by
    intro i
    have hT := Wd.smooth.continuousOn_tangentMapWithin (by simp) Wd.isOpen_W.uniqueMDiffOn
    have hin : ContinuousOn (fun y : Fin 2 → ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin 2 → ℝ)).symm (y, Pi.single i 1) :
          TangentBundle 𝓘(ℝ, Fin 2 → ℝ) (Fin 2 → ℝ))) Wd.W :=
      ((tangentBundleModelSpaceHomeomorph _).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have hcomp := hT.comp hin (fun y hy => hy)
    refine (hcomp.congr fun y hy => ?_).mono hKW
    change _ = (⟨Wd.ψ y, mfderivWithin 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ Wd.W y (Pi.single i 1)⟩ :
      TangentBundle I M)
    rw [mfderivWithin_of_isOpen Wd.isOpen_W hy]
  have hdψf : ∀ y ∈ whitneyHalf, ∀ w : Fin 2 → ℝ,
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y w) = 0 := by
    intro y hy w
    have hyW := hKW hy
    have hψd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y :=
      ((Wd.smooth y hyW).contMDiffAt (Wd.isOpen_W.mem_nhds hyW)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Wd.ψ y) := (hf (Wd.ψ y)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp y hfd hψd
    have hev : (f ∘ Wd.ψ) =ᶠ[𝓝 y] fun _ => c := by
      filter_upwards [Wd.isOpen_W.mem_nhds hyW] with z hz using Wd.level z hz
    have h0 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) (f ∘ Wd.ψ) y = 0 := by
      rw [hev.mfderiv_eq]
      simp
    have := congrArg (fun L => L w) (hcomp.symm.trans h0)
    exact this
  have hcoefT : ∀ i : Fin 2, ∃ cf : (Fin 2 → ℝ) → Fin (n - 1) → ℝ,
      ContinuousOn cf whitneyHalf ∧ ∀ y ∈ whitneyHalf, ∑ k, cf y k • E y k =
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (Pi.single i 1) : Fin n → ℝ) := fun i =>
    exists_continuousOn_frameCoeff hψK hEc hEi (hdψc i) (fun y hy => hEs y hy _ (hdψf y hy _))
  choose cT hcTc hcTe using hcoefT
  let Φ : (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) →
      (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ) := fun P v =>
    ∑ i : Fin 2, coordN v i • P.1 i + ∑ j : Fin (n - 3), coordN v (2 + j) • P.2 j
  have hcoord : ∀ (v : Fin (n - 1) → ℝ) (m : ℕ),
      coordN v m = ∑ t, v t * coordN (Pi.single t (1 : ℝ)) m := by
    intro v m
    unfold coordN
    split_ifs with h
    · simp [Pi.single_apply]
    · simp
  have hΦlin : ∀ P (v : Fin (n - 1) → ℝ), Φ P v = ∑ t, v t • Φ P (Pi.single t 1) := by
    intro P v
    simp only [Φ, hcoord v, Finset.sum_smul, smul_add, Finset.smul_sum, smul_smul,
      Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_comm
  have hΦ0 : ∀ P, Φ P 0 = 0 := by
    intro P
    simp [Φ, coordN]
  have hinjiff : ∀ P, Function.Injective (Φ P) ↔
      LinearIndependent ℝ (fun t : Fin (n - 1) => Φ P (Pi.single t 1)) := by
    intro P
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hP g hg
      have : Φ P g = Φ P 0 := by rw [hΦlin, hg, hΦ0]
      intro t
      exact congrFun (hP this) t
    · intro hP v w hvw
      have h1 : ∑ t, (v t - w t) • Φ P (Pi.single t 1) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ← hΦlin, hvw, sub_self]
      funext t
      exact sub_eq_zero.1 (hP _ h1 t)
  let U := {P : (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) |
    Function.Injective (Φ P)}
  have hUo : IsOpen U := by
    have hc : Continuous fun P : (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) =>
        fun t : Fin (n - 1) => Φ P (Pi.single t 1) := by
      refine continuous_pi fun t => ?_
      simp only [Φ]
      fun_prop
    have : U = (fun P => fun t : Fin (n - 1) => Φ P (Pi.single t 1)) ⁻¹'
        {g | LinearIndependent ℝ g} := by
      ext P
      exact hinjiff P
    rw [this]
    exact isOpen_setOfPred_linearIndependent.preimage hc
  have hfv : ∀ y, frameVec E y = Fintype.linearCombination ℝ (E y) := by
    intro y
    funext cc
    simp [frameVec, Fintype.linearCombination_apply]
  have hfvinj : ∀ y ∈ whitneyHalf, Function.Injective (frameVec E y) := by
    intro y hy a' b' hab
    have h1 : ∑ k, (a' k - b' k) • E y k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hab
    funext k
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hEi y hy) _ h1 k)
  have hmap : ∀ y ∈ whitneyHalf, ∀ (C : Fin (n - 3) → Fin (n - 1) → ℝ)
      (Z : Fin (n - 3) → TangentSpace I (Wd.ψ y)), (∀ j, Z j = frameVec E y (C j)) →
      ∀ v : Fin (n - 1) → ℝ,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
        ∑ j : Fin (n - 3), coordN v (2 + (j : ℕ)) • Z j =
        frameVec E y (Φ (fun i => cT i y, C) v) := by
    intro y hy C Z hZ v
    have he : (fun i : Fin 2 => coordN v i) =
        ∑ i : Fin 2, coordN v i • (Pi.single i (1 : ℝ) : Fin 2 → ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    let Dψ : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ) := mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y
    let Z' : Fin (n - 3) → Fin n → ℝ := Z
    change Dψ (fun i => coordN v i) + ∑ j : Fin (n - 3), coordN v (2 + (j : ℕ)) • Z' j = _
    rw [he, map_sum]
    simp only [map_smul]
    rw [hfv y]
    simp only [Φ, map_add, map_sum, map_smul]
    rw [← hfv y]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact (hcTe i y hy).symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact hZ j
  let Pm : (Fin 2 → ℝ) → (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ) :=
    fun y => (fun i => cT i y, fun j => cF j y)
  have hPc : ContinuousOn Pm whitneyHalf :=
    (continuousOn_pi.2 hcTc).prodMk (continuousOn_pi.2 hcFc)
  have hPU : Pm '' whitneyHalf ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    have hZ : ∀ j, (id (Fr y j) : TangentSpace I (Wd.ψ y)) = frameVec E y (cF j y) :=
      fun j => (hcFe j y hy).symm
    have h2 : Function.Injective (frameVec E y ∘ Φ (Pm y)) := by
      intro v w hvw
      apply hFr y hy
      exact (hmap y hy (fun j => cF j y) _ hZ v).trans
        (hvw.trans (hmap y hy (fun j => cF j y) _ hZ w).symm)
    exact h2.of_comp
  obtain ⟨δ, hδ, hδU⟩ := (hK.image_of_continuousOn hPc).exists_thickening_subset_open hUo hPU
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    nlinarith [(D.hrm q hq).2, D.rm_pos q hq]
  have hac : a ≤ c := by linarith [hfp.1]
  have hcb : c ≤ b := by linarith [hfq.2]
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by
    nlinarith [(D.hrm p hp).2, D.rm_pos p hp]
  obtain ⟨OL, hOL, hSOL, hGL, hsubL⟩ := leftCoord_submersion hf D hq hε (by linarith) hac hc₂.le
    (fun z hz x hx => hU z ⟨by linarith [hz.1], hz.2⟩ x hx)
  obtain ⟨OR, hOR, hSOR, hGR, hsubR⟩ := rightCoord_submersion hf D hp hε (by linarith) hc₁.le hcb
    (fun z hz x hx => hU z ⟨hz.1, by linarith [hz.2]⟩ x hx)
  have hYex : ∀ j : Fin (n - 3), ∃ Y : LevelField I f,
      (∀ y ∈ whitneyHalf, ∃ c' : Fin (n - 1) → ℝ, Y.Y (Wd.ψ y) = frameVec E y c' ∧
        ∀ k, |c' k - cF j y k| < δ) ∧
      ((j : ℕ) + 1 < ℓ → ∀ z ∈ D.leftSphere q hq ε c, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z'
          (Y.Y z') = 0) ∧
      (ℓ ≤ (j : ℕ) + 1 → ∀ z ∈ D.rightSphere p hp ε c, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z'
          (Y.Y z') = 0) := by
    intro j
    by_cases hj : (j : ℕ) + 1 < ℓ
    · obtain ⟨Y, hYt, hYa⟩ := exists_levelField_approx hf hOL hGL
        (D.isCompact_leftSphere q hq hRq c).isClosed hSOL (fun z hz => (hsubL z hz).2) hK hψK
        (Wd.inj.mono hKW) hreg hEc hEf hEi hEs (hcFc j) (fun y hy hS => by
          rw [show frameVec E y (cF j y) = Fr y j from hcFe j y hy]
          exact hFA y hy ((Wd.memA y (hKW hy)).1 hS) j hj) hδ
      exact ⟨Y, hYa, fun _ => hYt, fun h => absurd h (by omega)⟩
    · obtain ⟨Y, hYt, hYa⟩ := exists_levelField_approx hf hOR hGR
        (D.isCompact_rightSphere p hp hRp c).isClosed hSOR (fun z hz => (hsubR z hz).2) hK hψK
        (Wd.inj.mono hKW) hreg hEc hEf hEi hEs (hcFc j) (fun y hy hS => by
          rw [show frameVec E y (cF j y) = Fr y j from hcFe j y hy]
          exact hFB y hy ((Wd.memB y (hKW hy)).1 hS) j (by omega)) hδ
      exact ⟨Y, hYa, fun h => absurd h hj, fun _ => hYt⟩
  choose Ys hYa hYL hYR using hYex
  refine ⟨Ys, ?_, ?_, ?_⟩
  · intro y hy
    choose c' hc'e hc'c using fun j => hYa j y hy
    have hin : ((fun i => cT i y, c') :
        (Fin 2 → Fin (n - 1) → ℝ) × (Fin (n - 3) → Fin (n - 1) → ℝ)) ∈ U := by
      apply hδU
      rw [Metric.mem_thickening_iff]
      refine ⟨Pm y, mem_image_of_mem Pm hy, ?_⟩
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hδ, ?_⟩
      rw [dist_pi_lt_iff hδ]
      intro j
      rw [dist_pi_lt_iff hδ]
      intro k
      rw [Real.dist_eq]
      exact hc'c j k
    have h2 : Function.Injective (frameVec E y ∘ Φ (fun i => cT i y, c')) :=
      (hfvinj y hy).comp hin
    intro v w hvw
    apply h2
    exact (hmap y hy c' (fun j => (Ys j).Y (Wd.ψ y)) hc'e v).symm.trans
      (hvw.trans (hmap y hy c' _ hc'e w))
  · intro y hy h1
    have hmem := (Wd.memA y hy).2 h1
    have hev : ∀ j : Fin (n - 3), ∀ᶠ z in 𝓝 (Wd.ψ y), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0 := by
      intro j
      by_cases hj : (j : ℕ) + 1 < ℓ
      · obtain ⟨N, hN, hNz⟩ := hYL j hj _ hmem
        filter_upwards [hN] with z hz _ using hNz z hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hj
    exact ⟨_, Filter.eventually_all.2 hev, fun z hz j hj => hz j hj⟩
  · intro y hy h1
    have hmem := (Wd.memB y hy).2 h1
    have hev : ∀ j : Fin (n - 3), ∀ᶠ z in 𝓝 (Wd.ψ y), ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0 := by
      intro j
      by_cases hj : ℓ ≤ (j : ℕ) + 1
      · obtain ⟨N, hN, hNz⟩ := hYR j hj _ hmem
        filter_upwards [hN] with z hz _ using hNz z hz
      · exact Filter.Eventually.of_forall fun z h => absurd h hj
    exact ⟨_, Filter.eventually_all.2 hev, fun z hz j hj => hz j hj⟩

theorem exists_whitneyFrame (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {w₁ w₂ : Fin (D.chart q hq).k → ℝ} (hw₁ : w₁ ∈ D.sardZeros p hq ε c hp)
    (hw₂ : w₂ ∈ D.sardZeros p hq ε c hp) (hs₁ : D.sardSign p hq ε c hp w₁ = 1)
    (hs₂ : D.sardSign p hq ε c hp w₂ = -1)
    (Wd : D.WhitneyDisc c hp hq ε
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₁)))
      (D.flow (f q - ε - c) ((D.chart q hq).χ ((D.chart q hq).sphereParam ε w₂)))) :
    ∃ Ys : Fin (n - 3) → LevelField I f,
      (∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ y))) ∧
      (∀ y ∈ Wd.W, y 1 = 0 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0) ∧
      ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3),
        ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0 := by
  classical
  have hHc : IsCompact whitneyHalf := by
    have hcl : IsClosed whitneyHalf := by
      have h1 : IsClosed {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have h2 : IsClosed {y : Fin 2 → ℝ | 0 ≤ y 1} :=
        isClosed_le continuous_const (continuous_apply 1)
      exact h1.inter h2
    refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hcl ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |y 0| ≤ 1
      have h0 : y 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 1)]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · change |y 1| ≤ 1
      have h0 : y 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 0)]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hHconv : Convex ℝ whitneyHalf := by
    intro x hx y hy s t hs ht hst
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht' : t = 1 - s := by linarith
      subst ht'
      nlinarith [mul_nonneg hs ht, sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 0 - y 0)),
        mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x 1 - y 1))]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
  have hψc : ContinuousOn Wd.ψ whitneyHalf := Wd.smooth.continuousOn.mono Wd.half_subset
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hreg : ∀ y ∈ whitneyHalf, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) ≠ 0 := by
    intro y hy h0
    have hlev : f (Wd.ψ y) = c := Wd.level y (Wd.half_subset hy)
    have hcIcc : c ∈ Icc a b := ⟨by linarith [hfp.1, hv.1], by linarith [hfq.2, hv.1]⟩
    have hcU : ∀ x hx, ∀ z ∈ D.smallBall x hx, f z ≠ c := by
      intro x hx z hz hzc
      exact hv.2.2.2.2.2.2 z (by rw [hzc]; exact ⟨hc₁.le, hc₂.le⟩) x hx hz
    have h1 := D.dfV_eq_neg_one_of_level hcIcc hcU hlev
    rw [dfV, h0] at h1
    simp at h1
  obtain ⟨E, hEc, hE⟩ := exists_levelFrame_along (I := I) hf hHc hHconv hψc hreg
  have hEf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y j) = 0 :=
    fun y hy => (hE y hy).1
  have hEi : ∀ y ∈ whitneyHalf, LinearIndependent ℝ (E y) := fun y hy => (hE y hy).2
  obtain ⟨T, SL, SR, hW, hT, hSL, hSR⟩ := whitney_corner_frames hf D hp hq hkp hkq h6 hℓ hℓn hv
    hc₁ hc₂ hw₁ hw₂ hs₁ hs₂ Wd E hEc hEf hEi
  obtain ⟨Fb, hFbc, hFbi, hFbL, hFbR⟩ := exists_normalFrame_boundary hℓ (by omega) hW
  obtain ⟨Fr', hFr'c, hFr'i, hFr'L, hFr'R⟩ := exists_normalFrame_euclid hℓ (by omega)
    (by omega) hW.contT hW.indT Fb hFbc hFbi
  let Fr : (Fin 2 → ℝ) → Fin (n - 3) → (Fin n → ℝ) := fun y j => frameVec E y (Fr' y j)
  have hFc : ∀ j, ContinuousOn (fun y => (⟨Wd.ψ y, Fr y j⟩ : TangentBundle I M)) whitneyHalf := by
    intro j
    have hcj : ContinuousOn (fun y => Fr' y j) whitneyHalf :=
      (continuous_apply j).comp_continuousOn hFr'c
    exact continuousOn_frameVec_tangentBundle hψc hEc hcj
  have hFf : ∀ y ∈ whitneyHalf, ∀ j, mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (Fr y j) = 0 := by
    intro y hy j
    refine (map_sum (mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)).toLinearMap (fun k => Fr' y j k • E y k)
      Finset.univ).trans (Finset.sum_eq_zero fun k _ => ?_)
    refine (map_smul (mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y)).toLinearMap (Fr' y j k) (E y k)).trans ?_
    have h0 := hEf y hy k
    change Fr' y j k • mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ y) (E y k) = 0
    rw [h0, smul_zero]
  have hFA : ∀ y ∈ whitneyHalf, y 1 = 0 → ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (Wd.ψ y)
        (Fr y j) = 0 := by
    intro y hy hy1 j hj
    change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε)
      (Wd.ψ y) (frameVec E y (Fr' y j)) = 0
    rw [hFr'L y hy hy1 j hj, hFbL y hy hy1 j hj]
    exact hSL y hy hy1 _
  have hFB : ∀ y ∈ whitneyHalf, y 0 ^ 2 + y 1 ^ 2 = 1 → ∀ j : Fin (n - 3), ℓ ≤ (j : ℕ) + 1 →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (Wd.ψ y)
        (Fr y j) = 0 := by
    intro y hy hy1 j hj
    change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε)
      (Wd.ψ y) (frameVec E y (Fr' y j)) = 0
    rw [hFr'R y hy hy1 j hj, hFbR y hy hy1 j hj]
    exact hSR y hy hy1 _
  have hFr : ∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
        ∑ j : Fin (n - 3), coordN v (2 + j) • (id (Fr y j) : TangentSpace I (Wd.ψ y))) := by
    intro y hy
    set L := mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y with hLdef
    have hL : ∀ v : Fin (n - 1) → ℝ, (id (L (fun i => coordN v i)) : Fin n → ℝ) =
        ∑ i : Fin 2, coordN v i • frameVec E y (T y i) := by
      intro v
      have h1 : (fun i : Fin 2 => coordN v i) =
          ∑ i : Fin 2, coordN v i • (Pi.single i 1 : Fin 2 → ℝ) := by
        ext t
        fin_cases t <;> simp [Fin.sum_univ_two]
      rw [h1]
      refine (map_sum L.toLinearMap _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
      refine (map_smul L.toLinearMap _ _).trans ?_
      rw [hT y hy i]
      rfl
    have hexp : ∀ v : Fin (n - 1) → ℝ,
        (id (L (fun i => coordN v i)) : Fin n → ℝ) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • frameVec E y (Fr' y j) =
        ∑ k, (∑ i : Fin 2, coordN v i * T y i k +
          ∑ j : Fin (n - 3), coordN v (2 + j) * Fr' y j k) • E y k := by
      intro v
      rw [hL v]
      simp only [frameVec, Finset.smul_sum, smul_smul, add_smul, Finset.sum_smul,
        Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_comm
    intro v w hvw
    have h1 : ∑ k, (∑ i : Fin 2, coordN v i * T y i k +
          ∑ j : Fin (n - 3), coordN v (2 + j) * Fr' y j k) • E y k =
        ∑ k, (∑ i : Fin 2, coordN w i * T y i k +
          ∑ j : Fin (n - 3), coordN w (2 + j) * Fr' y j k) • E y k := by
      rw [← hexp v, ← hexp w]
      exact hvw
    have hc := Fintype.linearIndependent_iff.1 (hEi y hy)
      (fun k => (∑ i : Fin 2, coordN v i * T y i k +
          ∑ j : Fin (n - 3), coordN v (2 + j) * Fr' y j k) -
        (∑ i : Fin 2, coordN w i * T y i k +
          ∑ j : Fin (n - 3), coordN w (2 + j) * Fr' y j k))
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
    let g : Fin (2 + (n - 1 - 2)) → ℝ :=
      Fin.append (fun i : Fin 2 => coordN v i - coordN w i)
        (fun j : Fin (n - 1 - 2) => coordN v (2 + j) - coordN w (2 + j))
    have hg : ∑ i, g i • Fin.append (T y) (Fr' y) i = 0 := by
      rw [Fin.sum_univ_add]
      simp only [g, Fin.append_left, Fin.append_right]
      ext t
      have ht : (∑ i : Fin 2, coordN v i * T y i t +
          ∑ j : Fin (n - 1 - 2), coordN v (2 + j) * Fr' y j t) -
        (∑ i : Fin 2, coordN w i * T y i t +
          ∑ j : Fin (n - 1 - 2), coordN w (2 + j) * Fr' y j t) = 0 := hc t
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        sub_mul, Finset.sum_sub_distrib]
      linarith
    have hg0 := Fintype.linearIndependent_iff.1 (hFr'i y hy) g hg
    funext k
    have hvk : coordN v k = v k := by simp [coordN]
    have hwk : coordN w k = w k := by simp [coordN]
    by_cases hk : (k : ℕ) < 2
    · have h2 := hg0 (Fin.castAdd (n - 1 - 2) ⟨k, hk⟩)
      simp only [g, Fin.append_left] at h2
      linarith
    · have h2 := hg0 (Fin.natAdd 2 ⟨(k : ℕ) - 2, by have := k.isLt; omega⟩)
      simp only [g, Fin.append_right] at h2
      have e : 2 + ((k : ℕ) - 2) = k := by omega
      rw [e] at h2
      linarith
  exact levelFields_of_normalFrame hf D hp hq hkp hkq h6 hℓ hℓn hv hc₁ hc₂ Wd Fr hFc hFf hFr
    hFA hFB

theorem whitneyChart_of_frame (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    (hrm : ∀ x hx, D.rm x hx ^ 2 < 2 * |f x - c|) {x₁ x₂ : M}
    (Wd : D.WhitneyDisc c hp hq ε x₁ x₂) (Ys : Fin (n - 3) → LevelField I f)
    (hframe : ∀ y ∈ whitneyHalf, Function.Injective (fun v : Fin (n - 1) → ℝ =>
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ y (fun i => coordN v i) +
          ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ y)))
    (hA : ∀ y ∈ Wd.W, y 1 = 0 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3), (j : ℕ) + 1 < ℓ →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) z
          ((Ys j).Y z) = 0)
    (hB : ∀ y ∈ Wd.W, y 0 ^ 2 + y 1 ^ 2 = 1 → ∃ N ∈ 𝓝 (Wd.ψ y), ∀ z ∈ N, ∀ j : Fin (n - 3),
        ℓ ≤ (j : ℕ) + 1 →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) z
          ((Ys j).Y z) = 0) :
    ∃ η κ : ℝ, 0 < η ∧ ∃ Ch : D.CollarChart c κ, Ch.U = whitneyDom (n - 1) η ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ D.leftSphere q hq ε c ↔ y ∈ whitneyA (n - 1) ℓ) ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ) ∧
      Ch.φ (whitneyPt (n - 1) (-1)) = x₁ ∧ Ch.φ (whitneyPt (n - 1) 1) = x₂ := by
  classical
  have hcoordF : ∀ (y : Fin (n - 1) → ℝ) (k : Fin (n - 1)), coordN y k = y k := by
    intro y k
    simp [coordN, k.isLt]
  have habs : ∀ x b : ℝ, x ∈ uIcc 0 b → |x| ≤ |b| := by
    intro x b h
    rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  have hcoordc : ∀ j, Continuous (fun y : Fin (n - 1) → ℝ => coordN y j) := by
    intro j
    unfold coordN
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const
  obtain ⟨emb, hemb⟩ : ∃ emb : (Fin 2 → ℝ) → (Fin (n - 1) → ℝ), ∀ u (i : Fin (n - 1)),
      emb u i = if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else 0 :=
    ⟨fun u i => if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else 0, fun _ _ => rfl⟩
  have hemb0 : ∀ u, coordN (emb u) 0 = u 0 := by
    intro u; simp [coordN, hemb, show 0 < n - 1 by omega]
  have hemb1 : ∀ u, coordN (emb u) 1 = u 1 := by
    intro u; simp [coordN, hemb, show 1 < n - 1 by omega]
  have hembj : ∀ u (j : ℕ), 2 ≤ j → coordN (emb u) j = 0 := by
    intro u j hj
    unfold coordN
    split_ifs with h
    · rw [hemb]; simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, ↓reduceIte]
    · rfl
  have hembb : ∀ u, (fun i : Fin 2 => coordN (emb u) i) = u := by
    intro u
    funext i
    fin_cases i
    · exact hemb0 u
    · exact hemb1 u
  have hembc : Continuous emb := by
    apply continuous_pi
    intro i
    have : (fun u => emb u i) = fun u : Fin 2 → ℝ =>
        if (i : ℕ) = 0 then u 0 else if (i : ℕ) = 1 then u 1 else 0 := funext fun u => hemb u i
    rw [this]
    split_ifs
    · exact continuous_apply _
    · exact continuous_apply _
    · exact continuous_const
  have hHc : IsCompact whitneyHalf := by
    apply Metric.isCompact_of_isClosed_isBounded
    · change IsClosed {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1}
      exact (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const).inter (isClosed_le continuous_const (continuous_apply 1))
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
      intro y hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      have h := hy.1
      have h0 := sq_nonneg (y 0)
      have h1 := sq_nonneg (y 1)
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one] <;>
        linarith only [h, h0, h1]
  have hcN : ∀ (z : Fin (n - 1) → ℝ) (k : ℕ) (hk : k < n - 1), coordN z k = z ⟨k, hk⟩ := by
    intro z k hk
    simp [coordN, hk]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin (n - 1), (i0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin (n - 1), (i1 : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have hc0 : ∀ z : Fin (n - 1) → ℝ, coordN z 0 = z i0 := fun z => by
    rw [hcN z 0 (by omega)]; congr 1; exact Fin.ext hi0.symm
  have hc1 : ∀ z : Fin (n - 1) → ℝ, coordN z 1 = z i1 := fun z => by
    rw [hcN z 1 (by omega)]; congr 1; exact Fin.ext hi1.symm
  have hcases : ∀ i : Fin (n - 1), i = i0 ∨ i = i1 ∨ 2 ≤ (i : ℕ) := by
    intro i
    rcases Nat.lt_or_ge (i : ℕ) 2 with h | h
    · rcases Nat.lt_or_ge (i : ℕ) 1 with h' | h'
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Or.inl (Fin.ext (by omega)))
    · exact Or.inr (Or.inr h)
  have hwp : ∀ σ : ℝ, whitneyPt (n - 1) σ = emb ![σ, 0] := by
    intro σ
    funext i
    rw [hemb]
    simp only [whitneyPt]
    by_cases h0 : (i : ℕ) = 0
    · simp only [h0, ↓reduceIte, Matrix.cons_val_zero]
    · by_cases h1 : (i : ℕ) = 1
      · simp only [h1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
      · simp only [h0, h1, ↓reduceIte]
  have happrox : ∀ η : ℝ, 0 < η → ∀ y ∈ whitneyDom (n - 1) η, ∃ u ∈ whitneyHalf, dist y (emb u) < η ∧
      (coordN y 1 = 0 → u 1 = 0) := by
    intro η hη y hy
    obtain ⟨hy01, hy1, hyj⟩ := hy
    have hr0 : 0 < 1 + η := by linarith only [hη]
    have hy0a : |coordN y 0| < 1 + η :=
      abs_lt_of_sq_lt_sq (by linarith only [hy01, sq_nonneg (coordN y 1)]) hr0.le
    have hy1a : |coordN y 1| < 1 + η :=
      abs_lt_of_sq_lt_sq (by linarith only [hy01, sq_nonneg (coordN y 0)]) hr0.le
    have hshrink : ∀ x : ℝ, |x| < 1 + η → |x - x / (1 + η)| < η := by
      intro x hx
      have e1 : x - x / (1 + η) = x * (η / (1 + η)) := by field_simp; ring
      have hq : 0 < η / (1 + η) := div_pos hη hr0
      rw [e1, abs_mul, abs_of_pos hq]
      calc |x| * (η / (1 + η)) < (1 + η) * (η / (1 + η)) := mul_lt_mul_of_pos_right hx hq
        _ = η := by field_simp
    refine ⟨![coordN y 0 / (1 + η), max (coordN y 1) 0 / (1 + η)], ?_, ?_, ?_⟩
    · change (coordN y 0 / (1 + η)) ^ 2 + (max (coordN y 1) 0 / (1 + η)) ^ 2 ≤ 1 ∧
        0 ≤ max (coordN y 1) 0 / (1 + η)
      have hm : max (coordN y 1) 0 ^ 2 ≤ coordN y 1 ^ 2 := by
        rcases le_total (coordN y 1) 0 with h | h
        · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
        · rw [max_eq_left h]
      constructor
      · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
        linarith only [hm, hy01]
      · exact div_nonneg (le_max_right _ _) hr0.le
    · rw [dist_pi_lt_iff hη]
      intro i
      rw [hemb, Real.dist_eq]
      rcases hcases i with rfl | rfl | hi
      · simp only [hi0, ↓reduceIte, Matrix.cons_val_zero]
        rw [← hc0 y]
        exact hshrink _ hy0a
      · simp only [hi1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hc1 y]
        rcases le_total (coordN y 1) 0 with h | h
        · rw [max_eq_right h, zero_div, sub_zero, abs_of_nonpos h]
          linarith only [hy1]
        · rw [max_eq_left h]
          exact hshrink _ hy1a
      · simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte, sub_zero]
        rw [← hcoordF y i]
        exact hyj i hi
    · intro h
      change max (coordN y 1) 0 / (1 + η) = 0
      rw [h, max_self, zero_div]
  have happroxB : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ y ∈ whitneyDom (n - 1) η, y ∈ whitneyB (n - 1) ℓ →
      ∃ u ∈ whitneyHalf, u 0 ^ 2 + u 1 ^ 2 = 1 ∧ dist y (emb u) < η := by
    intro η hη hη1 y hy hyB
    obtain ⟨hy01, hy1, hyj⟩ := hy
    have hcirc : coordN y 0 ^ 2 + coordN y 1 ^ 2 = 1 := hyB.1
    have hfar : ∀ i : Fin (n - 1), 2 ≤ (i : ℕ) → |y i - emb ![0, 0] i| < η := by
      intro i hi
      rw [hemb]
      simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte, sub_zero]
      rw [← hcoordF y i]
      exact hyj i hi
    have hfar' : ∀ u : Fin 2 → ℝ, ∀ i : Fin (n - 1), 2 ≤ (i : ℕ) → |y i - emb u i| < η := by
      intro u i hi
      have h := hfar i hi
      rw [hemb] at h ⊢
      simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte] at h ⊢
      exact h
    rcases le_total 0 (coordN y 1) with h1 | h1
    · refine ⟨![coordN y 0, coordN y 1], (by change _ ≤ _ ∧ _; exact ⟨hcirc.le, h1⟩), hcirc, ?_⟩
      rw [dist_pi_lt_iff hη]
      intro i
      rw [Real.dist_eq]
      rcases hcases i with rfl | rfl | hi
      · rw [hemb]; simp only [hi0, ↓reduceIte, Matrix.cons_val_zero]
        rw [← hc0 y, sub_self, abs_zero]; exact hη
      · rw [hemb]; simp only [hi1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hc1 y, sub_self, abs_zero]; exact hη
      · exact hfar' _ i hi
    · have hy1sq : coordN y 1 ^ 2 < η := by
        have h2 : coordN y 1 ^ 2 < η ^ 2 := by
          rw [sq_lt_sq, abs_of_pos hη, abs_lt]; exact ⟨hy1, by linarith only [h1, hη]⟩
        have h3 : η ^ 2 ≤ η := by rw [sq]; exact mul_le_of_le_one_right hη.le hη1
        linarith only [h2, h3]
      have hy0le : |coordN y 0| ≤ 1 :=
        (sq_le_one_iff_abs_le_one _).1 (by linarith only [hcirc, sq_nonneg (coordN y 1)])
      have hy0sq : coordN y 0 ^ 2 ≤ |coordN y 0| := by
        rw [← sq_abs]
        have := mul_le_mul_of_nonneg_left hy0le (abs_nonneg (coordN y 0))
        rw [mul_one] at this
        rw [sq]; exact this
      set σ : ℝ := if 0 ≤ coordN y 0 then 1 else -1 with hσ
      have hσ1 : σ ^ 2 = 1 := by rw [hσ]; split_ifs <;> norm_num
      have hσd : |coordN y 0 - σ| < η := by
        rw [hσ]
        split_ifs with h0
        · rw [abs_of_nonneg h0] at hy0sq hy0le
          rw [abs_of_nonpos (by linarith only [hy0le])]
          linarith only [hy0sq, hcirc, hy1sq]
        · rw [abs_of_neg (not_le.1 h0)] at hy0sq hy0le
          rw [abs_of_nonneg (by linarith only [hy0le])]
          linarith only [hy0sq, hcirc, hy1sq]
      refine ⟨![σ, 0], (by change σ ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ∧ (0 : ℝ) ≤ 0; constructor <;> linarith only [hσ1]),
        by change σ ^ 2 + (0 : ℝ) ^ 2 = 1; linarith only [hσ1], ?_⟩
      rw [dist_pi_lt_iff hη]
      intro i
      rw [Real.dist_eq]
      rcases hcases i with rfl | rfl | hi
      · rw [hemb]; simp only [hi0, ↓reduceIte, Matrix.cons_val_zero]
        rw [← hc0 y]; exact hσd
      · rw [hemb]; simp only [hi1, one_ne_zero, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← hc1 y, sub_zero, abs_of_nonpos h1]; linarith only [hy1]
      · exact hfar' _ i hi
  have hdomo : ∀ η : ℝ, 0 < η → IsOpen (whitneyDom (n - 1) η) := by
    intro η hη
    have e1 : whitneyDom (n - 1) η =
        {y | coordN y 0 ^ 2 + coordN y 1 ^ 2 < (1 + η) ^ 2} ∩ {y | -η < coordN y 1} ∩
          ⋂ i : Fin (n - 1), {y | 2 ≤ (i : ℕ) → |y i| < η} := by
      ext y
      simp only [whitneyDom, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨h0, h1, hj⟩
        exact ⟨⟨h0, h1⟩, fun i hi => by rw [← hcoordF y i]; exact hj i hi⟩
      · rintro ⟨⟨h0, h1⟩, hi⟩
        refine ⟨h0, h1, fun j hj => ?_⟩
        by_cases h : j < n - 1
        · rw [hcN y j h]; exact hi ⟨j, h⟩ hj
        · simp only [coordN, h, ↓reduceDIte, abs_zero]; exact hη
    rw [e1]
    refine ((isOpen_lt (((hcoordc 0).pow 2).add ((hcoordc 1).pow 2)) continuous_const).inter
      (isOpen_lt continuous_const (hcoordc 1))).inter (isOpen_iInter_of_finite fun i => ?_)
    by_cases hi : 2 ≤ (i : ℕ)
    · simp only [hi, true_implies]
      exact isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
    · simp only [hi, false_implies, ofPred_true]
      exact isOpen_univ
  have hε : 0 < ε := hv.1
  have hrmp : 2 * ε < D.rm p hp ^ 2 := by linarith only [hv.2.2.2.1, hε]
  have hrmq : 2 * ε < D.rm q hq ^ 2 := by linarith only [hv.2.2.2.2.1, hε]
  have hUall := hv.2.2.2.2.2.2
  have hpS : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hqS : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hac : a ≤ c := by linarith only [hpS.1, hc₁, hε]
  have hcb : c ≤ b := by linarith only [hqS.2, hc₂, hε]
  have hcq : c ≤ f q - ε := hc₂.le
  have hpc : f p + ε ≤ c := hc₁.le
  have hUL : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUall y ⟨by linarith only [hy.1, hc₁], hy.2⟩
  have hUR : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUall y ⟨hy.1, by linarith only [hy.2, hc₂]⟩
  obtain ⟨κ, hκ, hκa, hκb, hκrm⟩ : ∃ κ : ℝ, 0 < κ ∧ a ≤ c - κ ∧ c + κ ≤ b ∧
      ∀ x (hx : x ∈ crit), D.rm x hx ^ 2 / 2 + κ < |f x - c| := by
    have h1 : ∀ x ∈ crit, ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ hx : x ∈ crit,
        D.rm x hx ^ 2 / 2 + κ < |f x - c| := by
      intro x hx
      have h0 : D.rm x hx ^ 2 / 2 + 0 < |f x - c| := by linarith only [hrm x hx]
      have hc : Continuous (fun κ : ℝ => D.rm x hx ^ 2 / 2 + κ) := by fun_prop
      filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h0)] with κ hκ _
      exact hκ
    have h2 := (Filter.eventually_all_finset crit).2 h1
    have h3 : ∀ᶠ κ in 𝓝 (0 : ℝ), κ < c - a ∧ κ < b - c :=
      (gt_mem_nhds (by linarith only [hpS.1, hc₁, hε] : (0 : ℝ) < c - a)).and
        (gt_mem_nhds (by linarith only [hqS.2, hc₂, hε] : (0 : ℝ) < b - c))
    obtain ⟨κ, ⟨hκ2, hκ3⟩, hκ0⟩ :=
      (((h2.and h3).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
        ∀ᶠ κ in 𝓝[>] (0 : ℝ), _ ∧ κ ∈ Ioi 0).exists
    exact ⟨κ, hκ0, by linarith only [hκ3.1], by linarith only [hκ3.2], fun x hx => hκ2 x hx hx⟩
  have hstrip : a ≤ c - κ ∧ c + κ ≤ b := ⟨hκa, hκb⟩
  have hmodel : ∀ x (hx : x ∈ crit), ∀ z ∈ (D.chart x hx).χ '' {w | morseNorm n w < D.rm x hx},
      f z ∉ Icc (c - κ) (c + κ) := by
    rintro x hx _ ⟨w, hw, rfl⟩ hz
    have hwR : morseNorm n w ≤ (D.chart x hx).R := (show morseNorm n w < D.rm x hx from hw).le.trans
      (D.hrm x hx).2
    have hfz := (D.chart x hx).hnorm w hwR
    rw [DifferentialGeometry.Topology.Morse.CellAttachment.morseNormalForm_split] at hfz
    have hsq := DifferentialGeometry.Topology.Morse.CellAttachment.morseNorm_sq_eq_negPart_add_posPart
      (D.chart x hx).hk w
    have hw0 : 0 ≤ morseNorm n w := ModelField.morseNorm_nonneg w
    have hwlt : morseNorm n w ^ 2 < D.rm x hx ^ 2 :=
      pow_lt_pow_left₀ (show morseNorm n w < D.rm x hx from hw) hw0 two_ne_zero
    have hdiff : |f ((D.chart x hx).χ w) - f x| < D.rm x hx ^ 2 / 2 := by
      have hP0 := sq_nonneg ‖negPart (D.chart x hx).hk w‖
      have hN0 := sq_nonneg ‖posPart (D.chart x hx).hk w‖
      rw [hfz, abs_lt]
      constructor <;> linarith only [hsq, hwlt, hP0, hN0]
    have h1 := hκrm x hx
    have h2 : |f x - c| ≤ |f x - f ((D.chart x hx).χ w)| + |f ((D.chart x hx).χ w) - c| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (f x) (f ((D.chart x hx).χ w))] at h2
    have h3 : |f ((D.chart x hx).χ w) - c| ≤ κ := abs_le.2 ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    linarith only [h1, h2, h3, hdiff]
  have hflow0 : ∀ (Z : LevelField I f) (x : M), Z.flow 0 x = x := fun Z x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hflowC : ∀ (Z : LevelField I f) (x : M), IsMIntegralCurve (fun t => Z.flow t x) Z.Y :=
    fun Z x => DifferentialGeometry.Analysis.ODE.curveAt_integralCurve _ _ x
  have hFL : ∀ (s : ℕ) (G : M → EuclideanSpace ℝ (Fin s)) (R : Set M),
      (∀ z ∈ R, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z) →
      ∀ (r : ℕ) (Z : Fin r → LevelField I f) (t : ℕ → ℝ) (x : M),
      (∀ s' : ℕ → ℝ, (∀ j, s' j ∈ uIcc 0 (t j)) →
        (List.finRange r).foldl (fun x j => (Z j).flow (s' j) x) x ∈ R) →
      (∀ j : Fin r, t j ≠ 0 → ∀ z ∈ R,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z ((Z j).Y z) = 0) →
      G ((List.finRange r).foldl (fun x j => (Z j).flow (t j) x) x) = G x := by
    intro s G R hGR r
    have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin s)) := IsBoundedSMul.continuousSMul
    induction r with
    | zero => intro Z t x _ _; simp
    | succ r ih =>
      intro Z t x hreg htan
      have hdec : ∀ t' : ℕ → ℝ,
          (List.finRange (r + 1)).foldl (fun x j => (Z j).flow (t' j) x) x =
            (Z (Fin.last r)).flow (t' r) ((List.finRange r).foldl
              (fun x j => (Z (Fin.castSucc j)).flow (t' j) x) x) := by
        intro t'
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
        simp
      have hcongr : ∀ t' t'' : ℕ → ℝ, (∀ j, j < r → t' j = t'' j) →
          (List.finRange r).foldl (fun x j => (Z (Fin.castSucc j)).flow (t' j) x) x =
          (List.finRange r).foldl (fun x j => (Z (Fin.castSucc j)).flow (t'' j) x) x := by
        intro t' t'' h
        apply List.foldl_ext
        intro a j _
        rw [h j j.isLt]
      set z := (List.finRange r).foldl (fun x j => (Z (Fin.castSucc j)).flow (t j) x) x with hz
      have hIH : G z = G x := by
        apply ih (fun j => Z (Fin.castSucc j)) t x
        · intro s' hs'
          have h1 := hreg (Function.update s' r 0) (by
            intro j
            by_cases hj : j = r
            · subst hj; simp
            · rw [Function.update_of_ne hj]; exact hs' j)
          rw [hdec, Function.update_self, hflow0] at h1
          rwa [hcongr (Function.update s' r 0) s'
            (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)] at h1
        · intro j hj z hz
          exact htan (Fin.castSucc j) (by simpa using hj) z hz
      rw [hdec, ← hz, ← hIH]
      by_cases ht : t r = 0
      · rw [ht, hflow0]
      have htanL := htan (Fin.last r) (by simpa using ht)
      set c : ℝ → M := fun u => (Z (Fin.last r)).flow u z with hc
      have hcR : ∀ u ∈ uIcc 0 (t r), c u ∈ R := by
        intro u hu
        have h1 := hreg (Function.update t r u) (by
          intro j
          by_cases hj : j = r
          · subst hj; simpa using hu
          · rw [Function.update_of_ne hj]; exact right_mem_uIcc)
        rw [hdec, Function.update_self, hcongr (Function.update t r u) t
          (fun j hj => Function.update_of_ne (ne_of_lt hj) _ _)] at h1
        exact h1
      have hderiv : ∀ u ∈ uIcc 0 (t r), HasDerivAt (G ∘ c) 0 u := by
        intro u hu
        have hGd := (hGR _ (hcR u hu)).hasMFDerivAt
        have hcomp := hGd.comp u (hflowC (Z (Fin.last r)) z u)
        have h2 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
        rw [hasDerivAt_iff_hasFDerivAt]
        refine h2.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        intro w
        have h0 := htanL _ (hcR u hu)
        change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (c u) ((show ℝ from w) • (Z (Fin.last r)).Y (c u)) =
          (ContinuousLinearMap.toSpanSingleton ℝ (0 : EuclideanSpace ℝ (Fin s))) w
        rw [map_smul, h0, smul_zero]
        exact (smul_zero (show ℝ from w)).symm
      have hconst : ∀ u ∈ Icc (0 ⊓ t r) (0 ⊔ t r), (G ∘ c) u = (G ∘ c) (0 ⊓ t r) := by
        apply constant_of_has_deriv_right_zero
        · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
        · intro u hu; exact (hderiv u (Ico_subset_Icc_self hu)).hasDerivWithinAt
      have h0 := hconst 0 left_mem_uIcc
      have h1 := hconst (t r) right_mem_uIcc
      have h3 : (G ∘ c) (t r) = (G ∘ c) 0 := h1.trans h0.symm
      simpa [hc, hflow0] using h3
  have hLA : ∀ (s : ℕ) (A : (Fin (n - 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (dg : (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (dG : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s)), Function.Injective A →
      (∀ u, dg (A u) = 0) → dg ≠ 0 → (∀ w, ∃ v, dg v = 0 ∧ dG v = w) →
      ∀ e : Fin s → Fin (n - 1), Function.Injective e →
      (∀ q, q ∉ Set.range e → dG (A (fun j => if q = j then 1 else 0)) = 0) →
      ∀ v : Fin (n - 1) → ℝ, (∀ q, q ∉ Finset.univ.image e → v q = 0) → dG (A v) = 0 → v = 0 := by
    intro s A dg dG hA hdgA hdg0 hsurj e he hoff v hv hAv
    have hn1 : 1 ≤ n := by omega
    have hle : LinearMap.range A ≤ LinearMap.ker dg := by
      rintro _ ⟨u, rfl⟩
      exact hdgA u
    have hrA : Module.finrank ℝ (LinearMap.range A) = n - 1 := by
      rw [LinearMap.finrank_range_of_inj hA, Module.finrank_fin_fun]
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, dg v₀ ≠ 0 := by
      by_contra h
      exact hdg0 (LinearMap.ext fun v => not_not.1 fun hv => h ⟨v, hv⟩)
    have hdgs : LinearMap.range dg = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / dg v₀) • v₀, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
    have hrk := LinearMap.finrank_range_add_finrank_ker dg
    rw [hdgs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    have heq : LinearMap.range A = LinearMap.ker dg :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hrA]; omega)
    have hLs : ∀ w, ∃ u, dG (A u) = w := by
      intro w
      obtain ⟨v, hv1, hv2⟩ := hsurj w
      have : v ∈ LinearMap.range A := by rw [heq]; exact hv1
      obtain ⟨u, rfl⟩ := this
      exact ⟨u, hv2⟩
    let Lm : (Fin (n - 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) := dG ∘ₗ A
    let M' : (Fin s → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin s) :=
      { toFun := fun u => ∑ i, u i • Lm (fun j => if e i = j then 1 else 0)
        map_add' := by
          intro u u'
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by
          intro c u
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    have hLmv : ∀ v, Lm v = M' (fun i => v (e i)) := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ Lm v]
      change _ = ∑ i, v (e i) • Lm (fun j => if e i = j then 1 else 0)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)), Finset.sum_image]
      · intro i _ i' _ h
        exact he h
      · intro q _ hq
        have : q ∉ Set.range e := by
          rintro ⟨i, rfl⟩
          exact hq (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        change v q • dG (A _) = 0
        rw [hoff q this, smul_zero]
    have hMs : Function.Surjective M' := by
      intro w
      obtain ⟨u, hu⟩ := hLs w
      exact ⟨fun i => u (e i), by rw [← hLmv]; exact hu⟩
    have hMi : Function.Injective M' :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hMs
    have hz : (fun i => v (e i)) = 0 := by
      apply hMi
      rw [← hLmv, map_zero]
      exact hAv
    funext q
    by_cases hq : q ∈ Finset.univ.image e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      exact congr_fun hz i
    · exact hv q hq
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (n - 1) → ℝ) → M, Φ = flowChart 2 (n - 3) Ys Wd.ψ := ⟨_, rfl⟩
  obtain ⟨hsm, hlev, hder⟩ := flowChart_spec (m := n - 1) hf (show n - 1 = 2 + (n - 3) by omega)
    Ys Wd.ψ Wd.isOpen_W Wd.smooth
  set W' : Set (Fin (n - 1) → ℝ) := {y | (fun i : Fin 2 => coordN y i) ∈ Wd.W} with hW'
  have hbasec : Continuous (fun y : Fin (n - 1) → ℝ => fun i : Fin 2 => coordN y i) :=
    continuous_pi fun i => hcoordc i
  have hW'o : IsOpen W' := Wd.isOpen_W.preimage hbasec
  have hΦsm : ContMDiffOn 𝓘(ℝ, Fin (n - 1) → ℝ) I ∞ Φ W' := by rw [hΦ]; exact hsm
  have hΦcont : ContinuousOn Φ W' := hΦsm.continuousOn
  have hΦlevW : ∀ y ∈ W', f (Φ y) = c := fun y hy => by rw [hΦ, hlev]; exact Wd.level _ hy
  have hΦfold : ∀ y, Φ y = (List.finRange (n - 3)).foldl
      (fun x j => (Ys j).flow (coordN y (2 + j)) x) (Wd.ψ fun i => coordN y i) := fun y => by
    rw [hΦ]; rfl
  have hfold0 : ∀ (l : List (Fin (n - 3))) (x : M), l.foldl (fun x j => (Ys j).flow 0 x) x = x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons j l ih => intro x; rw [List.foldl_cons, hflow0]; exact ih x
  have hΦemb : ∀ u, Φ (emb u) = Wd.ψ u := by
    intro u
    rw [hΦfold, hembb]
    have : (fun x (j : Fin (n - 3)) => (Ys j).flow (coordN (emb u) (2 + j)) x) =
        fun x j => (Ys j).flow 0 x := by
      funext x j; rw [hembj u _ (by omega)]
    rw [this, hfold0]
  have hembW' : ∀ u ∈ Wd.W, emb u ∈ W' := fun u hu => by
    change (fun i : Fin 2 => coordN (emb u) i) ∈ Wd.W
    rw [hembb]; exact hu
  have hΦd : ∀ u ∈ Wd.W, ∀ v, mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u) v =
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I Wd.ψ u (fun i => coordN v i) +
        ∑ j : Fin (n - 3), coordN v (2 + j) • (Ys j).Y (Wd.ψ u) := by
    intro u hu v
    have h := hder (emb u) (hembW' u hu) (fun j hj => hembj u j hj) v
    rw [hembb] at h
    rw [hΦ]
    exact h
  have hΦimm : ∀ u ∈ whitneyHalf,
      Function.Injective (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u)) := by
    intro u hu v w hvw
    apply hframe u hu
    have h1 := hΦd u (Wd.half_subset hu) v
    have h2 := hΦd u (Wd.half_subset hu) w
    simp only
    rw [← h1, ← h2]
    exact hvw
  have hK₀c : IsCompact (emb '' whitneyHalf) := hHc.image hembc
  have hK₀W' : emb '' whitneyHalf ⊆ W' := by
    rintro _ ⟨u, hu, rfl⟩; exact hembW' u (Wd.half_subset hu)
  obtain ⟨U₀, hU₀o, hK₀U₀, hU₀W', hU₀ch⟩ := D.exists_collarChart_of_injOn hf hκ hstrip hmodel Φ
    hW'o hΦsm hΦlevW hK₀c hK₀W' (by rintro _ ⟨u, hu, rfl⟩; exact hΦimm u hu)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ h
      rw [hΦemb, hΦemb] at h
      rw [Wd.inj (Wd.half_subset hu) (Wd.half_subset hu') h])
  obtain ⟨δU, hδU, hUsub⟩ := hK₀c.exists_thickening_subset_open hU₀o hK₀U₀
  clear hsm hlev hder hΦ hmodel hκrm hframe
  have hblock : ∀ (s : ℕ) (G : M → EuclideanSpace ℝ (Fin s)) (O : Set M), IsOpen O →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O →
      ∀ (P : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)) (z₀ : Fin (n - 1) → ℝ) (u₀ : Fin 2 → ℝ),
      Continuous P → ContDiffAt ℝ 1 P z₀ → Function.Injective (fderiv ℝ P z₀) →
      P z₀ = emb u₀ → u₀ ∈ whitneyHalf → Wd.ψ u₀ ∈ O →
      mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ u₀) ≠ 0 →
      (∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I (Wd.ψ u₀),
        mfderiv I 𝓘(ℝ, ℝ) f (Wd.ψ u₀) v = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Wd.ψ u₀) v = w) →
      ∀ (T : Fin (n - 3) → Prop),
      (∃ N ∈ 𝓝 (Wd.ψ u₀), ∀ z ∈ N, ∀ j, T j →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z ((Ys j).Y z) = 0) →
      ∀ e : Fin s → Fin (n - 1), Function.Injective e →
      (∀ᶠ z in 𝓝 z₀, (∀ i, z (e i) = z₀ (e i)) →
        (fun i : Fin 2 => coordN (P z) i) ∈ Wd.W ∧
          G (Wd.ψ (fun i : Fin 2 => coordN (P z) i)) = 0 ∧
          ∀ j : Fin (n - 3), coordN (P z) (2 + j) ≠ 0 → T j) →
      ∀ᶠ z in 𝓝 z₀, (G (Φ (P z)) = 0 ↔ ∀ i, z (e i) = z₀ (e i)) := by
    intro s G O hO hGs P z₀ u₀ hPc hPd hPinj hPz₀ hu₀ hψO hdg hsurj T hN e he hPlane
    have : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin s)) := IsBoundedSMul.continuousSMul
    have : ContinuousSMul ℝ (Fin (n - 1) → ℝ) := IsBoundedSMul.continuousSMul
    obtain ⟨N, hNn, hNt⟩ := hN
    have hu₀W : u₀ ∈ Wd.W := Wd.half_subset hu₀
    have hy0W' : emb u₀ ∈ W' := hembW' u₀ hu₀W
    have hΦp : Φ (emb u₀) = Wd.ψ u₀ := hΦemb u₀
    have hRo : IsOpen (O ∩ interior N) := hO.inter isOpen_interior
    have hψR : Wd.ψ u₀ ∈ O ∩ interior N := ⟨hψO, mem_interior_iff_mem_nhds.2 hNn⟩
    have hGR : ∀ z ∈ O ∩ interior N, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z :=
      fun z hz => ((hGs z hz.1).contMDiffAt (hO.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hΦca : ContinuousAt Φ (emb u₀) := hΦcont.continuousAt (hW'o.mem_nhds hy0W')
    have hpre : Φ ⁻¹' (O ∩ interior N) ∩ W' ∈ 𝓝 (emb u₀) :=
      Filter.inter_mem (hΦca.preimage_mem_nhds (by rw [hΦp]; exact hRo.mem_nhds hψR))
        (hW'o.mem_nhds hy0W')
    obtain ⟨ρ₀, hρ₀, hρ₀R⟩ := Metric.mem_nhds_iff.1 hpre
    have hy0j : ∀ i : Fin (n - 1), 2 ≤ (i : ℕ) → emb u₀ i = 0 := by
      intro i hi
      rw [hemb]
      simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte]
    set F : (Fin (n - 1) → ℝ) → EuclideanSpace ℝ (Fin s) := fun z => G (Φ (P z)) with hFdef
    have hP : ∀ᶠ z in 𝓝 z₀, (∀ j ∈ Finset.univ.image e, z j = z₀ j) → F z = 0 := by
      filter_upwards [hPlane, hPc.continuousAt.preimage_mem_nhds (by rw [hPz₀]; exact Metric.ball_mem_nhds (emb u₀) hρ₀)]
        with z hz hzb hplane'
      have hplane : ∀ i, z (e i) = z₀ (e i) := fun i =>
        hplane' (e i) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨hbW, hG0, hT⟩ := hz hplane
      change G (Φ (P z)) = 0
      rw [hΦfold]
      refine (hFL s G (O ∩ interior N) hGR (n - 3) Ys (fun k => coordN (P z) (2 + k))
        (Wd.ψ fun i => coordN (P z) i) ?_ ?_).trans hG0
      · intro s' hs'
        let y' : Fin (n - 1) → ℝ := fun i => if (i : ℕ) < 2 then P z i else s' ((i : ℕ) - 2)
        have hy'b : ∀ i : ℕ, i < 2 → coordN y' i = coordN (P z) i := by
          intro i hi
          simp [y', coordN, show i ≤ 1 by omega]
        have hy'j : ∀ k : ℕ, k < n - 3 → coordN y' (2 + k) = s' k := by
          intro k hk
          simp [y', coordN, show 2 + k < n - 1 by omega, show ¬ 2 + k ≤ 1 by omega]
        have hmem : y' ∈ Φ ⁻¹' (O ∩ interior N) ∩ W' := hρ₀R (by
          rw [Metric.mem_ball, dist_pi_lt_iff hρ₀]
          intro i
          have h3 := (dist_pi_lt_iff hρ₀).1 (Metric.mem_ball.1 hzb) i
          simp only [y']
          split_ifs with hi
          · exact h3
          · rw [hy0j i (by omega), Real.dist_eq, sub_zero]
            rw [hy0j i (by omega), Real.dist_eq, sub_zero] at h3
            have h1 := habs _ _ (hs' ((i : ℕ) - 2))
            have h2 : coordN (P z) (2 + ((i : ℕ) - 2)) = P z i := by
              rw [show 2 + ((i : ℕ) - 2) = (i : ℕ) by omega, hcoordF]
            simp only [h2] at h1
            linarith only [h1, h3])
        have hb' : (fun i : Fin 2 => coordN y' i) = fun i : Fin 2 => coordN (P z) i := by
          funext i; exact hy'b i i.isLt
        have h1 := hmem.1
        rw [mem_preimage, hΦfold, hb'] at h1
        have hfun : (fun x (j : Fin (n - 3)) => (Ys j).flow (coordN y' (2 + j)) x) =
            fun x j => (Ys j).flow (s' j) x := by
          funext x j
          rw [hy'j j j.isLt]
        rw [hfun] at h1
        exact h1
      · intro j hj z' hz'
        exact hNt z' (interior_subset hz'.2) j (hT j hj)
    have hΦdiff : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) :=
      ((hΦsm _ hy0W').contMDiffAt (hW'o.mem_nhds hy0W')).mdifferentiableAt (by simp)
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀)) := by
      rw [hΦp]; exact hGR _ hψR
    have hGΦ : ContMDiffAt 𝓘(ℝ, Fin (n - 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ (G ∘ Φ)
        (emb u₀) := by
      have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G (Φ (emb u₀)) := by
        rw [hΦp]; exact (hGs _ hψO).contMDiffAt (hO.mem_nhds hψO)
      exact h1.comp (emb u₀) ((hΦsm _ hy0W').contMDiffAt (hW'o.mem_nhds hy0W'))
    have hGΦd : ContDiffAt ℝ 1 (G ∘ Φ) (P z₀) := by
      rw [hPz₀]; exact (contMDiffAt_iff_contDiffAt.1 hGΦ).of_le (by simp)
    have hF : ContDiffAt ℝ 1 F z₀ := hGΦd.comp z₀ hPd
    have hFdiff : DifferentiableAt ℝ ((G ∘ Φ) ∘ P) z₀ := (hGΦd.comp z₀ hPd).differentiableAt one_ne_zero
    have hvan : ∀ u : Fin (n - 1) → ℝ, (∀ i, u (e i) = 0) → fderiv ℝ F z₀ u = 0 := by
      intro u hu
      have hline : HasDerivAt (fun t : ℝ => z₀ + t • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z₀
      have h1 : HasDerivAt (fun t : ℝ => F (z₀ + t • u)) (fderiv ℝ F z₀ u) 0 := by
        have hFd : HasFDerivAt F (fderiv ℝ F z₀) (z₀ + (0 : ℝ) • u) := by
          rw [zero_smul, add_zero]; exact hFdiff.hasFDerivAt
        exact hFd.comp_hasDerivAt 0 hline
      have hc0 : Tendsto (fun t : ℝ => z₀ + t • u) (𝓝 0) (𝓝 z₀) :=
        (by fun_prop : Continuous fun t : ℝ => z₀ + t • u).tendsto' 0 z₀ (by simp)
      have h2 : (fun t : ℝ => F (z₀ + t • u)) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [hc0.eventually hP] with t ht
        apply ht
        intro j hj
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
        simp [hu i]
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin s))).congr_of_eventuallyEq h2)
    have hchain : ∀ v, fderiv ℝ F z₀ v = mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) (fderiv ℝ P z₀ v)) := by
      intro v
      have hGΦdiff : DifferentiableAt ℝ (G ∘ Φ) (P z₀) := hGΦd.differentiableAt one_ne_zero
      have e1 : F = (G ∘ Φ) ∘ P := rfl
      rw [e1, fderiv_comp z₀ hGΦdiff (hPd.differentiableAt one_ne_zero)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [hPz₀]
      have hc := mfderiv_comp (emb u₀) hGd hΦdiff
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc (fderiv ℝ P z₀ v)
    have hgd : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Φ (emb u₀)) := (hf _).mdifferentiableAt (by simp)
    have hloc : (f ∘ Φ) =ᶠ[𝓝 (emb u₀)] fun _ => c := by
      filter_upwards [hW'o.mem_nhds hy0W'] with y hy using hΦlevW y hy
    have hdgA : ∀ u, mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀))
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) u) = 0 := by
      intro u
      have h1 := mfderiv_comp (emb u₀) hgd hΦdiff
      rw [hloc.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero] at h1
      have h2 := DFunLike.congr_fun h1 u
      exact h2.symm
    have hinj : ∀ v : Fin (n - 1) → ℝ, (∀ j, j ∉ Finset.univ.image e → v j = 0) →
        fderiv ℝ F z₀ v = 0 → v = 0 := by
      intro v hv hFv
      have hdg' : mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀)) ≠ 0 := by rw [hΦp]; exact hdg
      have hsurj' : ∀ w : EuclideanSpace ℝ (Fin s), ∃ v' : TangentSpace I (Φ (emb u₀)),
          mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀)) v' = 0 ∧
            mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀)) v' = w := by
        rw [hΦp]; exact hsurj
      have hAinj : Function.Injective
          ((mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀)).toLinearMap ∘ₗ
            (fderiv ℝ P z₀).toLinearMap) :=
        (hΦimm u₀ hu₀).comp hPinj
      refine hLA s ((mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀)).toLinearMap ∘ₗ
            (fderiv ℝ P z₀).toLinearMap)
        (mfderiv I 𝓘(ℝ, ℝ) f (Φ (emb u₀))).toLinearMap
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))).toLinearMap
        hAinj (fun u => hdgA _) ?_ hsurj' e he ?_ v hv ?_
      · intro h
        apply hdg'
        exact ContinuousLinearMap.coe_injective h
      · intro q hq
        change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))
          (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀)
            (fderiv ℝ P z₀ (fun j => if q = j then 1 else 0))) = 0
        rw [← hchain]
        apply hvan
        intro i
        rw [ite_eq_right_iff]
        rintro rfl
        exact absurd ⟨i, rfl⟩ hq
      · change mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (Φ (emb u₀))
          (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I Φ (emb u₀) (fderiv ℝ P z₀ v)) = 0
        rw [← hchain]
        exact hFv
    filter_upwards [zero_set_eq_of_fderiv F z₀ hF (Finset.univ.image e) hP hinj] with z hz
    change F z = 0 ↔ _
    rw [hz]
    simp
  clear hFL hLA hΦfold
  have hLnear : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ ρ > 0, ∀ y, dist y (emb ![t, 0]) < ρ →
      (Φ y ∈ D.leftSphere q hq ε c ↔ y ∈ whitneyA (n - 1) ℓ) := by
    intro t ht
    set u₀ : Fin 2 → ℝ := ![t, 0] with hu₀def
    have hu₀1 : u₀ 1 = 0 := rfl
    have hu₀ : u₀ ∈ whitneyHalf := by
      change t ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ∧ (0 : ℝ) ≤ 0
      have := (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ⟨ht.1, ht.2⟩)
      constructor
      · linarith only [this]
      · exact le_rfl
    have hu₀W := Wd.half_subset hu₀
    have hψL : Wd.ψ u₀ ∈ D.leftSphere q hq ε c := (Wd.memA u₀ hu₀W).2 hu₀1
    obtain ⟨O, hO, hSO, hGs, hsub⟩ := leftCoord_submersion hf D hq hε hrmq hac hcq hUL
    obtain ⟨-, hLball⟩ :=
      (mem_leftSphere_iff_coord hf D hq hε hrmq hac hcq hUL (Wd.level u₀ hu₀W)).1 hψL
    let e : Fin (n - (D.chart q hq).k) → Fin (n - 1) :=
      fun i => ⟨if (i : ℕ) = 0 then 1 else i + ℓ, by have := i.isLt; split_ifs <;> omega⟩
    have he : Function.Injective e := by
      intro i i' h
      have h' := congrArg Fin.val h
      simp only [e] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    have he0 : ∀ i : Fin (n - (D.chart q hq).k), (i : ℕ) = 0 → ((e i : Fin (n - 1)) : ℕ) = 1 := by
      intro i hi; simp [e, hi]
    have he1 : ∀ i : Fin (n - (D.chart q hq).k), (i : ℕ) ≠ 0 →
        ((e i : Fin (n - 1)) : ℕ) = i + ℓ := by
      intro i hi; simp [e, hi]
    have hembe : ∀ i, emb u₀ (e i) = 0 := by
      intro i
      rw [hemb]
      by_cases hi : (i : ℕ) = 0
      · simp only [he0 i hi, one_ne_zero, ↓reduceIte]
        exact hu₀1
      · simp only [he1 i hi, show (i : ℕ) + ℓ ≠ 0 by omega, show (i : ℕ) + ℓ ≠ 1 by omega,
          ↓reduceIte]
    have hy0W' := hembW' u₀ hu₀W
    have hPlane : ∀ᶠ z in 𝓝 (emb u₀), (∀ i, z (e i) = emb u₀ (e i)) →
        (fun i : Fin 2 => coordN (id z) i) ∈ Wd.W ∧
          D.leftCoord q hq ε (Wd.ψ (fun i : Fin 2 => coordN (id z) i)) = 0 ∧
          ∀ j : Fin (n - 3), coordN (id z) (2 + j) ≠ 0 → (j : ℕ) + 1 < ℓ := by
      filter_upwards [hW'o.mem_nhds hy0W'] with z hz hpl
      simp only [hembe] at hpl
      simp only [id]
      have hz1 : coordN z 1 = 0 := by
        have h := hpl ⟨0, by omega⟩
        rw [hcN z 1 (by omega)]
        have h2 : e ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (he0 _ rfl)
        rw [h2] at h
        exact h
      have hbW : (fun i : Fin 2 => coordN z i) ∈ Wd.W := hz
      refine ⟨hbW, ?_, ?_⟩
      · have hmem : Wd.ψ (fun i : Fin 2 => coordN z i) ∈ D.leftSphere q hq ε c :=
          (Wd.memA _ hbW).2 hz1
        exact ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hcq hUL (Wd.level _ hbW)).1 hmem).1
      · intro j hj
        by_contra hjl
        apply hj
        have := j.isLt
        have h := hpl ⟨2 + j - ℓ, by omega⟩
        have h2 : e ⟨2 + j - ℓ, by omega⟩ = ⟨2 + j, by omega⟩ :=
          Fin.ext (by rw [he1 _ (by change 2 + (j : ℕ) - ℓ ≠ 0; omega)]; change 2 + (j : ℕ) - ℓ + ℓ = 2 + j; omega)
        rw [h2] at h
        rw [hcN z _ (by omega)]
        exact h
    have hblk := hblock _ (D.leftCoord q hq ε) O hO hGs id (emb u₀) u₀ continuous_id contDiffAt_id
      (by rw [fderiv_id]; exact fun a b h => h) rfl hu₀ (hSO hψL) (hsub _ hψL).1 (hsub _ hψL).2
      (fun j => (j : ℕ) + 1 < ℓ) (hA u₀ hu₀W hu₀1) e he hPlane
    have hball : ∀ᶠ z in 𝓝 (emb u₀), D.flow (c - (f q - ε)) (Φ z) ∈
        (D.chart q hq).χ '' {w | morseNorm n w < D.rm q hq} := by
      have hopen := (D.chart q hq).isOpen_image_of_lt (D.rm_lt_R' q hq).le
      have hca : ContinuousAt (fun z => D.flow (c - (f q - ε)) (Φ z)) (emb u₀) :=
        (D.continuous_flow _).continuousAt.comp (hΦcont.continuousAt (hW'o.mem_nhds hy0W'))
      exact hca.preimage_mem_nhds (hopen.mem_nhds (by simp only [hΦemb]; exact hLball))
    have hlev0 : ∀ᶠ z in 𝓝 (emb u₀), f (Φ z) = c := by
      filter_upwards [hW'o.mem_nhds hy0W'] with z hz using hΦlevW z hz
    have hev : ∀ᶠ z in 𝓝 (emb u₀),
        (Φ z ∈ D.leftSphere q hq ε c ↔ z ∈ whitneyA (n - 1) ℓ) := by
      filter_upwards [hblk, hball, hlev0] with z hz1 hz2 hz3
      rw [mem_leftSphere_iff_coord hf D hq hε hrmq hac hcq hUL hz3, and_iff_left hz2]
      simp only [id] at hz1
      rw [hz1]
      simp only [hembe]
      change (∀ i, z (e i) = 0) ↔ coordN z 1 = 0 ∧ ∀ j, ℓ + 1 ≤ j → coordN z j = 0
      constructor
      · intro h
        refine ⟨?_, fun j hj => ?_⟩
        · have h1 := h ⟨0, by omega⟩
          rw [hcN z 1 (by omega)]
          have h2 : e ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (he0 _ rfl)
          rw [h2] at h1
          exact h1
        · by_cases hjn : j < n - 1
          · have h1 := h ⟨j - ℓ, by omega⟩
            have h2 : e ⟨j - ℓ, by omega⟩ = ⟨j, hjn⟩ :=
              Fin.ext (by rw [he1 _ (by change j - ℓ ≠ 0; omega)]; change j - ℓ + ℓ = j; omega)
            rw [h2] at h1
            rw [hcN z j hjn]
            exact h1
          · simp [coordN, hjn]
      · rintro ⟨h1, hj⟩ i
        by_cases hi : (i : ℕ) = 0
        · have h2 : e i = ⟨1, by omega⟩ := Fin.ext (he0 i hi)
          rw [h2, ← hcN z 1]
          exact h1
        · have h2 : e i = ⟨i + ℓ, by have := i.isLt; omega⟩ := Fin.ext (he1 i hi)
          rw [h2, ← hcN z]
          exact hj _ (by omega)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ρ, hρ, fun y hy => hρs hy⟩
  have hRnear : ∀ u₀ ∈ whitneyHalf, u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 → ∃ ρ > 0, ∀ y,
      dist y (emb u₀) < ρ → (Φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ) := by
    intro u₀ hu₀ hcirc
    have hu₀W := Wd.half_subset hu₀
    have hy0W' := hembW' u₀ hu₀W
    have hψR : Wd.ψ u₀ ∈ D.rightSphere p hp ε c := (Wd.memB u₀ hu₀W).2 hcirc
    obtain ⟨O, hO, hSO, hGs, hsub⟩ := rightCoord_submersion hf D hp hε hrmp hpc hcb hUR
    obtain ⟨-, hRball⟩ :=
      (mem_rightSphere_iff_coord hf D hp hε hrmp hpc hcb hUR (Wd.level u₀ hu₀W)).1 hψR
    obtain ⟨P, hP⟩ : ∃ P : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ), ∀ z i, P z i =
        if (i : ℕ) = 0 then u₀ 0 * (z i0 + √(1 - z i1 ^ 2)) - u₀ 1 * z i1
        else if (i : ℕ) = 1 then u₀ 1 * (z i0 + √(1 - z i1 ^ 2)) + u₀ 0 * z i1 else z i :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ), ∀ y i, Q y i =
        if (i : ℕ) = 0 then (u₀ 0 * y i0 + u₀ 1 * y i1) - √(1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2)
        else if (i : ℕ) = 1 then -u₀ 1 * y i0 + u₀ 0 * y i1 else y i :=
      ⟨_, fun _ _ => rfl⟩
    have hP0 : ∀ z, P z i0 = u₀ 0 * (z i0 + √(1 - z i1 ^ 2)) - u₀ 1 * z i1 := fun z => by
      rw [hP]; simp only [hi0, ↓reduceIte]
    have hP1 : ∀ z, P z i1 = u₀ 1 * (z i0 + √(1 - z i1 ^ 2)) + u₀ 0 * z i1 := fun z => by
      rw [hP]; simp only [hi1, one_ne_zero, ↓reduceIte]
    have hPj : ∀ z (i : Fin (n - 1)), 2 ≤ (i : ℕ) → P z i = z i := fun z i hi => by
      rw [hP]; simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hQ0 : ∀ y, Q y i0 = (u₀ 0 * y i0 + u₀ 1 * y i1) -
        √(1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2) := fun y => by
      rw [hQ]; simp only [hi0, ↓reduceIte]
    have hQ1 : ∀ y, Q y i1 = -u₀ 1 * y i0 + u₀ 0 * y i1 := fun y => by
      rw [hQ]; simp only [hi1, one_ne_zero, ↓reduceIte]
    have hQj : ∀ y (i : Fin (n - 1)), 2 ≤ (i : ℕ) → Q y i = y i := fun y i hi => by
      rw [hQ]; simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte]
    have hQP : ∀ z, Q (P z) = z := by
      intro z
      have h1 : u₀ 0 * P z i0 + u₀ 1 * P z i1 = z i0 + √(1 - z i1 ^ 2) := by
        rw [hP0, hP1]; linear_combination (z i0 + √(1 - z i1 ^ 2)) * hcirc
      have h2 : -u₀ 1 * P z i0 + u₀ 0 * P z i1 = z i1 := by
        rw [hP0, hP1]; linear_combination (z i1) * hcirc
      funext i
      rcases hcases i with rfl | rfl | hi
      · rw [hQ0, h1, h2]; ring
      · rw [hQ1, h2]
      · rw [hQj _ _ hi, hPj _ _ hi]
    have hPQ : ∀ y, P (Q y) = y := by
      intro y
      have h1 : Q y i0 + √(1 - Q y i1 ^ 2) = u₀ 0 * y i0 + u₀ 1 * y i1 := by
        rw [hQ0, hQ1]; ring
      funext i
      rcases hcases i with rfl | rfl | hi
      · rw [hP0, h1, hQ1]; linear_combination (y i) * hcirc
      · rw [hP1, h1, hQ1]; linear_combination (y i) * hcirc
      · rw [hPj _ _ hi, hQj _ _ hi]
    have hPz : P 0 = emb u₀ := by
      funext i
      rw [hemb]
      rcases hcases i with rfl | rfl | hi
      · rw [hP0]; simp [hi0]
      · rw [hP1]; simp [hi1]
      · rw [hPj _ _ hi]
        simp only [show (i : ℕ) ≠ 0 by omega, show (i : ℕ) ≠ 1 by omega, ↓reduceIte, Pi.zero_apply]
    have hQz : Q (emb u₀) = 0 := by rw [← hPz, hQP]
    have hPc : Continuous P := by
      apply continuous_pi
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hP0]; fun_prop
      · simp only [hP1]; fun_prop
      · simp only [hPj _ _ hi]; fun_prop
    have hQc : Continuous Q := by
      apply continuous_pi
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hQ0]; fun_prop
      · simp only [hQ1]; fun_prop
      · simp only [hQj _ _ hi]; fun_prop
    have ha0 : ∀ x : Fin (n - 1) → ℝ, ContDiffAt ℝ 1 (fun z : Fin (n - 1) → ℝ => z i0) x :=
      fun x => (contDiff_apply ℝ (fun _ => ℝ) i0).contDiffAt
    have ha1 : ∀ x : Fin (n - 1) → ℝ, ContDiffAt ℝ 1 (fun z : Fin (n - 1) → ℝ => z i1) x :=
      fun x => (contDiff_apply ℝ (fun _ => ℝ) i1).contDiffAt
    have hsqd : ContDiffAt ℝ 1 (fun z : Fin (n - 1) → ℝ => √(1 - z i1 ^ 2)) 0 :=
      (contDiffAt_const.sub ((ha1 0).pow 2)).sqrt (by simp)
    have hPd : ContDiffAt ℝ 1 P 0 := by
      apply contDiffAt_pi.2
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hP0]
        exact (contDiffAt_const.mul ((ha0 0).add hsqd)).sub (contDiffAt_const.mul (ha1 0))
      · simp only [hP1]
        exact (contDiffAt_const.mul ((ha0 0).add hsqd)).add (contDiffAt_const.mul (ha1 0))
      · simp only [hPj _ _ hi]
        exact (contDiff_apply ℝ (fun _ => ℝ) i).contDiffAt
    have hQd : DifferentiableAt ℝ Q (P 0) := by
      have hw1 : ContDiffAt ℝ 1 (fun y : Fin (n - 1) → ℝ => -u₀ 1 * y i0 + u₀ 0 * y i1) (P 0) :=
        (contDiffAt_const.mul (ha0 _)).add (contDiffAt_const.mul (ha1 _))
      have hs : ContDiffAt ℝ 1 (fun y : Fin (n - 1) → ℝ =>
          √(1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2)) (P 0) := by
        refine (contDiffAt_const.sub (hw1.pow 2)).sqrt ?_
        have e1 : -u₀ 1 * P 0 i0 + u₀ 0 * P 0 i1 = 0 := by
          have := congrArg (fun y => y i1) (hQP 0)
          simp only [hQ1] at this
          rw [this]; rfl
        rw [e1]; norm_num
      apply differentiableAt_pi.2
      intro i
      rcases hcases i with rfl | rfl | hi
      · simp only [hQ0]
        exact (((contDiffAt_const.mul (ha0 _)).add (contDiffAt_const.mul (ha1 _))).sub
          hs).differentiableAt one_ne_zero
      · simp only [hQ1]
        exact hw1.differentiableAt one_ne_zero
      · simp only [hQj _ _ hi]
        exact ((contDiff_apply ℝ (fun _ => ℝ) i).contDiffAt (x := P 0) (n := 1)).differentiableAt one_ne_zero
    have hPinj : Function.Injective (fderiv ℝ P 0) := by
      have hcomp := fderiv_comp (0 : Fin (n - 1) → ℝ) hQd (hPd.differentiableAt one_ne_zero)
      have hid : Q ∘ P = id := funext hQP
      rw [hid, fderiv_id] at hcomp
      intro v w hvw
      have h3 := congrArg (fderiv ℝ Q (P 0)) hvw
      have h1 := DFunLike.congr_fun hcomp v
      have h2 := DFunLike.congr_fun hcomp w
      simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.coe_comp,
        Function.comp_apply] at h1 h2
      rw [h1, h2]
      exact h3
    let e : Fin (D.chart p hp).k → Fin (n - 1) :=
      fun i => ⟨if (i : ℕ) = 0 then 0 else i + 1, by have := i.isLt; split_ifs <;> omega⟩
    have he : Function.Injective e := by
      intro i i' h
      have h' := congrArg Fin.val h
      simp only [e] at h'
      apply Fin.ext
      split_ifs at h' <;> omega
    have he0 : ∀ i : Fin (D.chart p hp).k, (i : ℕ) = 0 → e i = i0 := fun i hi =>
      Fin.ext (by simp [e, hi, hi0])
    have he1 : ∀ i : Fin (D.chart p hp).k, (i : ℕ) ≠ 0 → ((e i : Fin (n - 1)) : ℕ) = i + 1 := by
      intro i hi; simp [e, hi]
    have hPlane : ∀ᶠ z in 𝓝 (0 : Fin (n - 1) → ℝ),
        (∀ i, z (e i) = (0 : Fin (n - 1) → ℝ) (e i)) →
        (fun i : Fin 2 => coordN (P z) i) ∈ Wd.W ∧
          D.rightCoord p hp ε (Wd.ψ (fun i : Fin 2 => coordN (P z) i)) = 0 ∧
          ∀ j : Fin (n - 3), coordN (P z) (2 + j) ≠ 0 → ℓ ≤ (j : ℕ) + 1 := by
      have hPt : Tendsto P (𝓝 0) (𝓝 (emb u₀)) := hPc.tendsto' 0 _ hPz
      have hit : Tendsto (fun z : Fin (n - 1) → ℝ => z i1) (𝓝 0) (𝓝 0) :=
        (continuous_apply i1).tendsto' 0 0 rfl
      filter_upwards [hPt.eventually (hW'o.mem_nhds hy0W'),
        hit.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
        with z hzW hz1 hpl
      have hz0 : z i0 = 0 := by
        have h := hpl ⟨0, by omega⟩
        rw [he0 _ rfl] at h
        exact h
      have hbW : (fun i : Fin 2 => coordN (P z) i) ∈ Wd.W := hzW
      have hz1' : 0 ≤ 1 - z i1 ^ 2 := by
        have := (sq_le_one_iff_abs_le_one (z i1)).2 (abs_le.2 ⟨hz1.1.le, hz1.2.le⟩)
        linarith only [this]
      have hcircz : (fun i : Fin 2 => coordN (P z) i) 0 ^ 2 +
          (fun i : Fin 2 => coordN (P z) i) 1 ^ 2 = 1 := by
        change coordN (P z) 0 ^ 2 + coordN (P z) 1 ^ 2 = 1
        rw [hc0, hc1, hP0, hP1, hz0, zero_add]
        have hs := Real.sq_sqrt hz1'
        linear_combination (√(1 - z i1 ^ 2) ^ 2 + z i1 ^ 2) * hcirc + hs
      refine ⟨hbW, ?_, ?_⟩
      · have hmem := (Wd.memB _ hbW).2 hcircz
        exact ((mem_rightSphere_iff_coord hf D hp hε hrmp hpc hcb hUR (Wd.level _ hbW)).1 hmem).1
      · intro j hj
        by_contra hjl
        apply hj
        have := j.isLt
        have h := hpl ⟨1 + j, by omega⟩
        have h2 : e ⟨1 + j, by omega⟩ = ⟨2 + j, by omega⟩ :=
          Fin.ext (by rw [he1 _ (by change 1 + (j : ℕ) ≠ 0; omega)]; change 1 + (j : ℕ) + 1 = 2 + j; omega)
        rw [h2] at h
        rw [hcN (P z) _ (by omega), hPj _ _ (by change 2 ≤ 2 + (j : ℕ); omega)]
        exact h
    have hblk := hblock _ (D.rightCoord p hp ε) O hO hGs P 0 u₀ hPc hPd hPinj hPz hu₀ (hSO hψR)
      (hsub _ hψR).1 (hsub _ hψR).2 (fun j => ℓ ≤ (j : ℕ) + 1) (hB u₀ hu₀W hcirc) e he hPlane
    have hQt : Tendsto Q (𝓝 (emb u₀)) (𝓝 0) := hQc.tendsto' _ _ hQz
    have hembi0 : emb u₀ i0 = u₀ 0 := by rw [hemb]; simp [hi0]
    have hembi1 : emb u₀ i1 = u₀ 1 := by rw [hemb]; simp [hi1]
    have hw0 : ∀ᶠ y in 𝓝 (emb u₀), 0 < u₀ 0 * y i0 + u₀ 1 * y i1 := by
      have hcont : Continuous (fun y : Fin (n - 1) → ℝ => u₀ 0 * y i0 + u₀ 1 * y i1) := by fun_prop
      have hval : u₀ 0 * emb u₀ i0 + u₀ 1 * emb u₀ i1 = 1 := by
        rw [hembi0, hembi1]; linear_combination hcirc
      exact (hcont.tendsto' _ 1 hval).eventually (lt_mem_nhds zero_lt_one)
    have hw1 : ∀ᶠ y in 𝓝 (emb u₀), (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2 < 1 := by
      have hcont : Continuous (fun y : Fin (n - 1) → ℝ => (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2) := by
        fun_prop
      have hval : (-u₀ 1 * emb u₀ i0 + u₀ 0 * emb u₀ i1) ^ 2 = 0 := by
        rw [hembi0, hembi1]; ring
      exact (hcont.tendsto' _ 0 hval).eventually (gt_mem_nhds zero_lt_one)
    have hball : ∀ᶠ z in 𝓝 (emb u₀), D.flow (c - (f p + ε)) (Φ z) ∈
        (D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp} := by
      have hopen := (D.chart p hp).isOpen_image_of_lt (D.rm_lt_R' p hp).le
      have hca : ContinuousAt (fun z => D.flow (c - (f p + ε)) (Φ z)) (emb u₀) :=
        (D.continuous_flow _).continuousAt.comp (hΦcont.continuousAt (hW'o.mem_nhds hy0W'))
      exact hca.preimage_mem_nhds (hopen.mem_nhds (by simp only [hΦemb]; exact hRball))
    have hlev0 : ∀ᶠ z in 𝓝 (emb u₀), f (Φ z) = c := by
      filter_upwards [hW'o.mem_nhds hy0W'] with z hz using hΦlevW z hz
    have hev : ∀ᶠ y in 𝓝 (emb u₀),
        (Φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ) := by
      filter_upwards [hQt.eventually hblk, hw0, hw1, hball, hlev0] with y h1 h2 h3 h4 h5
      rw [hPQ y] at h1
      rw [mem_rightSphere_iff_coord hf D hp hε hrmp hpc hcb hUR h5, and_iff_left h4, h1]
      simp only [Pi.zero_apply]
      change _ ↔ coordN y 0 ^ 2 + coordN y 1 ^ 2 = 1 ∧ ∀ j, 2 ≤ j → j ≤ ℓ → coordN y j = 0
      rw [hc0, hc1]
      have hkey : Q y i0 = 0 ↔ y i0 ^ 2 + y i1 ^ 2 = 1 := by
        rw [hQ0, sub_eq_zero]
        have hww : (u₀ 0 * y i0 + u₀ 1 * y i1) ^ 2 + (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2 =
            y i0 ^ 2 + y i1 ^ 2 := by
          linear_combination (y i0 ^ 2 + y i1 ^ 2) * hcirc
        constructor
        · intro h
          rw [← hww, h, Real.sq_sqrt (by linarith only [h3])]
          ring
        · intro h
          rw [show 1 - (-u₀ 1 * y i0 + u₀ 0 * y i1) ^ 2 = (u₀ 0 * y i0 + u₀ 1 * y i1) ^ 2 by
            linarith only [hww, h], Real.sqrt_sq h2.le]
      constructor
      · intro h
        refine ⟨hkey.1 (by have h' := h ⟨0, by omega⟩; rwa [he0 _ rfl] at h'), fun j hj2 hjl => ?_⟩
        have h' := h ⟨j - 1, by omega⟩
        have he' : e ⟨j - 1, by omega⟩ = ⟨j, by omega⟩ :=
          Fin.ext (by rw [he1 _ (by change j - 1 ≠ 0; omega)]; change j - 1 + 1 = j; omega)
        rw [he', hQj _ _ (by change 2 ≤ j; omega)] at h'
        rw [hcN y j (by omega)]
        exact h'
      · rintro ⟨h0, hj⟩ i
        by_cases hi : (i : ℕ) = 0
        · rw [he0 i hi]
          exact hkey.2 h0
        · have he' : e i = ⟨i + 1, by have := i.isLt; omega⟩ := Fin.ext (he1 i hi)
          rw [he', hQj _ _ (by change 2 ≤ (i : ℕ) + 1; omega), ← hcN y]
          exact hj _ (by omega) (by have := i.isLt; omega)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ρ, hρ, fun y hy => hρs hy⟩
  clear hblock hA hB hΦd hΦimm hUL hUR hUall hflow0 hflowC hfold0 hcN hcases hc0 hc1 hemb0 hemb1 hembj hembb habs
  have hSLc : IsClosed (D.leftSphere q hq ε c) :=
    (D.isCompact_leftSphere q hq (hrmq.le.trans (pow_le_pow_left₀ (D.rm_pos q hq).le (D.hrm q hq).2 2)) c).isClosed
  have hSRc : IsClosed (D.rightSphere p hp ε c) :=
    (D.isCompact_rightSphere p hp (hrmp.le.trans (pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2)) c).isClosed
  have hu2 : ∀ u : Fin 2 → ℝ, u = ![u 0, u 1] := by
    intro u; funext i; fin_cases i <;> rfl
  set KA := emb '' (whitneyHalf ∩ {u | u 1 = 0}) with hKA
  set KB := emb '' (whitneyHalf ∩ {u | u 0 ^ 2 + u 1 ^ 2 = 1}) with hKB
  have hKAc : IsCompact KA :=
    (hHc.inter_right (isClosed_eq (continuous_apply 1) continuous_const)).image hembc
  have hKBc : IsCompact KB :=
    (hHc.inter_right (isClosed_eq (by fun_prop) continuous_const)).image hembc
  have hKAi : KA ⊆ interior {y | Φ y ∈ D.leftSphere q hq ε c ↔ y ∈ whitneyA (n - 1) ℓ} := by
    rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
    have ht : u 0 ∈ Icc (-1 : ℝ) 1 := by
      have h := hu.1
      have h1 : u 1 = 0 := hu1
      rw [h1] at h
      have := (sq_le_one_iff_abs_le_one (u 0)).1 (by linarith only [h])
      exact abs_le.1 this
    obtain ⟨ρ, hρ, hρs⟩ := hLnear (u 0) ht
    have hue : emb ![u 0, 0] = emb u := by rw [← (show u 1 = 0 from hu1), ← hu2]
    rw [hue] at hρs
    exact mem_interior_iff_mem_nhds.2 (Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun y hy => hρs y hy⟩)
  have hKBi : KB ⊆ interior {y | Φ y ∈ D.rightSphere p hp ε c ↔ y ∈ whitneyB (n - 1) ℓ} := by
    rintro _ ⟨u, ⟨hu, hu1⟩, rfl⟩
    obtain ⟨ρ, hρ, hρs⟩ := hRnear u hu hu1
    exact mem_interior_iff_mem_nhds.2 (Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun y hy => hρs y hy⟩)
  obtain ⟨δA, hδA, hAsub⟩ := hKAc.exists_thickening_subset_open isOpen_interior hKAi
  obtain ⟨δB, hδB, hBsub⟩ := hKBc.exists_thickening_subset_open isOpen_interior hKBi
  clear hLnear hRnear hKAi hKBi
  have hVAo : IsOpen (W' ∩ Φ ⁻¹' (D.leftSphere q hq ε c)ᶜ) :=
    hΦcont.isOpen_inter_preimage hW'o hSLc.isOpen_compl
  have hVBo : IsOpen (W' ∩ Φ ⁻¹' (D.rightSphere p hp ε c)ᶜ) :=
    hΦcont.isOpen_inter_preimage hW'o hSRc.isOpen_compl
  have hFA : emb '' whitneyHalf \ Metric.thickening (δA / 2) KA ⊆
      W' ∩ Φ ⁻¹' (D.leftSphere q hq ε c)ᶜ := by
    rintro _ ⟨⟨u, hu, rfl⟩, hnot⟩
    refine ⟨hK₀W' ⟨u, hu, rfl⟩, fun hmem => hnot ?_⟩
    rw [hΦemb] at hmem
    have hu1 := (Wd.memA u (Wd.half_subset hu)).1 hmem
    exact Metric.self_subset_thickening (by positivity) _ ⟨u, ⟨hu, hu1⟩, rfl⟩
  have hFB : emb '' whitneyHalf \ Metric.thickening (δB / 2) KB ⊆
      W' ∩ Φ ⁻¹' (D.rightSphere p hp ε c)ᶜ := by
    rintro _ ⟨⟨u, hu, rfl⟩, hnot⟩
    refine ⟨hK₀W' ⟨u, hu, rfl⟩, fun hmem => hnot ?_⟩
    rw [hΦemb] at hmem
    have hu1 := (Wd.memB u (Wd.half_subset hu)).1 hmem
    exact Metric.self_subset_thickening (by positivity) _ ⟨u, ⟨hu, hu1⟩, rfl⟩
  obtain ⟨δA', hδA', hA'sub⟩ :=
    (hK₀c.diff Metric.isOpen_thickening).exists_thickening_subset_open hVAo hFA
  obtain ⟨δB', hδB', hB'sub⟩ :=
    (hK₀c.diff Metric.isOpen_thickening).exists_thickening_subset_open hVBo hFB
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min δU (min (δA / 2) (min (δB / 2) (min δA' (min δB' 1)))) :=
    ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min hδU (lt_min (half_pos hδA) (lt_min (half_pos hδB) (lt_min hδA' (lt_min hδB' one_pos))))
  obtain ⟨hηU, h'⟩ := le_min_iff.1 (hηdef.le)
  obtain ⟨hηA, h'⟩ := le_min_iff.1 h'
  obtain ⟨hηB, h'⟩ := le_min_iff.1 h'
  obtain ⟨hηA', h'⟩ := le_min_iff.1 h'
  obtain ⟨hηB', hη1⟩ := le_min_iff.1 h'
  have hdomU : whitneyDom (n - 1) η ⊆ U₀ := fun y hy => by
    obtain ⟨u, hu, hdist, -⟩ := happrox η hη y hy
    exact hUsub (Metric.mem_thickening_iff.2 ⟨emb u, ⟨u, hu, rfl⟩, hdist.trans_le hηU⟩)
  obtain ⟨Ch, hChU, hChφ⟩ := hU₀ch _ hdomU (hdomo η hη)
  refine ⟨η, κ, hη, Ch, hChU, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hChφ]
    by_cases hyA : y ∈ Metric.thickening δA KA
    · have h := interior_subset (hAsub hyA)
      exact h
    · obtain ⟨u, hu, hdist, hu1⟩ := happrox η hη y hy
      have hnotA : y ∉ whitneyA (n - 1) ℓ := by
        intro hA'
        exact hyA (Metric.mem_thickening_iff.2
          ⟨emb u, ⟨u, ⟨hu, hu1 hA'.1⟩, rfl⟩, hdist.trans_le (by linarith only [hηA, hδA])⟩)
      have hz : emb u ∉ Metric.thickening (δA / 2) KA := by
        intro hz
        obtain ⟨a', ha', hda⟩ := Metric.mem_thickening_iff.1 hz
        exact hyA (Metric.mem_thickening_iff.2
          ⟨a', ha', by linarith only [dist_triangle y (emb u) a', hdist, hda, hηA]⟩)
      have hnotS : Φ y ∉ D.leftSphere q hq ε c :=
        (hA'sub (Metric.mem_thickening_iff.2
          ⟨emb u, ⟨⟨u, hu, rfl⟩, hz⟩, hdist.trans_le hηA'⟩)).2
      exact iff_of_false hnotS hnotA
  · intro y hy
    rw [hChφ]
    by_cases hyB : y ∈ Metric.thickening δB KB
    · have h := interior_subset (hBsub hyB)
      exact h
    · obtain ⟨u, hu, hdist, -⟩ := happrox η hη y hy
      have hnotB : y ∉ whitneyB (n - 1) ℓ := by
        intro hB'
        obtain ⟨u', hu', hc', hd'⟩ := happroxB η hη hη1 y hy hB'
        exact hyB (Metric.mem_thickening_iff.2
          ⟨emb u', ⟨u', ⟨hu', hc'⟩, rfl⟩, hd'.trans_le (by linarith only [hηB, hδB])⟩)
      have hz : emb u ∉ Metric.thickening (δB / 2) KB := by
        intro hz
        obtain ⟨a', ha', hda⟩ := Metric.mem_thickening_iff.1 hz
        exact hyB (Metric.mem_thickening_iff.2
          ⟨a', ha', by linarith only [dist_triangle y (emb u) a', hdist, hda, hηB]⟩)
      have hnotS : Φ y ∉ D.rightSphere p hp ε c :=
        (hB'sub (Metric.mem_thickening_iff.2
          ⟨emb u, ⟨⟨u, hu, rfl⟩, hz⟩, hdist.trans_le hηB'⟩)).2
      exact iff_of_false hnotS hnotB
  · rw [hChφ, hwp, hΦemb, Wd.corner₁]
  · rw [hChφ, hwp, hΦemb, Wd.corner₂]

end GradientLikeStrip

namespace BlockConfig

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {ℓ : ℕ}

theorem exists_whitney_filling (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) {x₁ x₂ : M} {r : ℝ}
    (hr : 0 < r) (hr4 : r < 1 / 4) {N : Set (Fin 2 → ℝ)} {ψ₀ : (Fin 2 → ℝ) → M}
    (hN : whitneyBand r ⊆ N)
    (hcol : B.D.IsWhitneyCollar B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε x₁ x₂ N ψ₀)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    ∃ F : (Fin 2 → ℝ) → M, ContinuousOn F whitneyHalf ∧ (∀ y ∈ whitneyHalf, f (F y) = B.c) ∧
      (∀ y ∈ whitneyBand (r / 2), F y = ψ₀ y) ∧
      (ℓ = 2 → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 2) → F y ∉ B.rightSphere p) ∧
      (ℓ + 3 = n → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 2) → F y ∉ B.leftSphere q) := by
  classical
  have _ := hf
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hRS : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
    simp [BlockConfig.rightSphere, hpc]
  have hLS : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
    simp [BlockConfig.leftSphere, hqc]
  obtain ⟨Y, hY, hYc, hYR, hYL, hYmem⟩ : ∃ Y : Set M, SimplyConnectedSpace ↥Y ∧
      (∀ x ∈ Y, f x = B.c) ∧ (ℓ = 2 → ∀ x ∈ Y, x ∉ B.rightSphere p) ∧
      (ℓ + 3 = n → ∀ x ∈ Y, x ∉ B.leftSphere q) ∧
      (∀ x, f x = B.c → x ∉ B.rightSphere p → x ∉ B.leftSphere q → x ∈ Y) := by
    by_cases h2 : ℓ = 2
    · exact ⟨f ⁻¹' {B.c} \ B.rightSphere p, hπR h2, fun x hx => hx.1, fun _ x hx => hx.2,
        fun h => absurd h (by have := hℓ; have := hℓn; omega), fun x hx hR _ => ⟨hx, hR⟩⟩
    · by_cases h3 : ℓ + 3 = n
      · exact ⟨f ⁻¹' {B.c} \ B.leftSphere q, hπL h3, fun x hx => hx.1,
          fun h => absurd h h2, fun _ x hx => hx.2, fun x hx _ hL => ⟨hx, hL⟩⟩
      · exact ⟨f ⁻¹' {B.c}, hπ, fun x hx => hx, fun h => absurd h h2, fun h => absurd h h3,
          fun x hx _ _ => hx⟩
  set R : ℝ := 1 - r / 2 with hRdef
  have hR0 : 0 < R := by rw [hRdef]; linarith
  have hR1 : R < 1 := by rw [hRdef]; linarith
  have hnsq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
    intro z
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | r / 2 ≤ z.ofLp 1} ∩ Metric.closedBall 0 R with hSdef
  have hS_closed : IsClosed S := by
    refine IsClosed.inter ?_ Metric.isClosed_closedBall
    exact isClosed_le continuous_const
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  have hS_mem : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ S ↔ r / 2 ≤ z.ofLp 1 ∧ ‖z‖ ≤ R := by
    intro z
    simp [hSdef]
  have hint : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ interior S ↔ r / 2 < z.ofLp 1 ∧ ‖z‖ < R := by
    intro z
    constructor
    · intro hz
      have hz' : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hz'
      constructor
      · let v : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (1 : Fin 2) (δ / 2)
        have hv : ‖v‖ = δ / 2 := by
          simp only [v, PiLp.norm_single, Real.norm_eq_abs]
          exact abs_of_pos (by linarith)
        have hmem : z - v ∈ S := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv]
          linarith
        have h1 := ((hS_mem _).1 hmem).1
        have : (z - v).ofLp 1 = z.ofLp 1 - δ / 2 := by
          simp [v]
        linarith
      · have hzS : z ∈ S := interior_subset hz
        have hzR := ((hS_mem z).1 hzS).2
        rcases lt_or_eq_of_le hzR with h | h
        · exact h
        · exfalso
          have hmem : (1 + δ / (2 * R)) • z ∈ S := by
            apply hball
            rw [Metric.mem_ball, dist_eq_norm]
            have : (1 + δ / (2 * R)) • z - z = (δ / (2 * R)) • z := by
              rw [add_smul, one_smul]; abel
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), h]
            field_simp
            linarith
          have h2 := ((hS_mem _).1 hmem).2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), h] at h2
          have : 0 < δ / (2 * R) * R := by positivity
          nlinarith
    · rintro ⟨h1, h2⟩
      have hO : IsOpen {z : EuclideanSpace ℝ (Fin 2) | r / 2 < z.ofLp 1 ∧ ‖z‖ < R} := by
        refine IsOpen.inter ?_ ?_
        · exact isOpen_lt continuous_const
            ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
        · exact isOpen_lt continuous_norm continuous_const
      refine interior_maximal ?_ hO ⟨h1, h2⟩
      rintro w ⟨hw1, hw2⟩
      exact (hS_mem w).2 ⟨hw1.le, hw2.le⟩
  have hS_conv : Convex ℝ S := by
    refine Convex.inter ?_ (convex_closedBall 0 R)
    exact convex_halfSpace_ge
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).isLinear) (r / 2)
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset inter_subset_right
  have hS_ne : (interior S).Nonempty := by
    refine ⟨WithLp.toLp 2 ![0, 1 / 2], (hint _).2 ⟨?_, ?_⟩⟩
    · simp; linarith
    · rw [← sq_lt_sq₀ (norm_nonneg _) hR0.le, hnsq]
      simp; nlinarith
  obtain ⟨h, hhi, hhc, hhf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hS_conv hS_ne hS_bdd
  rw [hS_closed.closure_eq] at hhc
  rw [hS_closed.frontier_eq] at hhf
  have hsqy : ∀ y : Fin 2 → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    intro y; rw [hnsq]
  have hSy : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ S ↔ r / 2 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ R ^ 2 := by
    intro y
    rw [hS_mem, ← hsqy, sq_le_sq₀ (norm_nonneg _) hR0.le]
  have hinty : ∀ y : Fin 2 → ℝ,
      WithLp.toLp 2 y ∈ interior S ↔ r / 2 < y 1 ∧ y 0 ^ 2 + y 1 ^ 2 < R ^ 2 := by
    intro y
    rw [hint, ← hsqy, sq_lt_sq₀ (norm_nonneg _) hR0.le]
  have hband_out : ∀ y ∈ whitneyBand (r / 2), WithLp.toLp 2 y ∉ interior S := by
    intro y hy hin
    rw [hinty] at hin
    rcases hy.2 with h1 | h1
    · linarith [hin.1]
    · rw [hRdef] at hin; linarith [hin.2]
  have hin_of : ∀ y ∈ whitneyHalf, WithLp.toLp 2 y ∉ interior S → y ∈ whitneyBand (r / 2) := by
    intro y hy hin
    refine ⟨hy, ?_⟩
    rw [hinty, not_and_or, not_lt, not_lt] at hin
    rcases hin with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (by rw [hRdef] at h1; exact h1)
  have hband_mono : whitneyBand (r / 2) ⊆ whitneyBand r := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    rcases hy.2 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (le_trans (by nlinarith) h1)
  have hψc : ContinuousOn ψ₀ N := hcol.smooth.continuousOn
  have hfr : ∀ w ∈ S \ interior S, w.ofLp ∈ whitneyBand (r / 2) ∧ r / 2 ≤ w.ofLp 1 ∧
      w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 ≤ R ^ 2 := by
    intro w hw
    rw [← WithLp.toLp_ofLp 2 w] at hw
    have h1 := (hSy _).1 hw.1
    refine ⟨hin_of _ ⟨by nlinarith, by linarith⟩ hw.2, h1⟩
  have hfrψ : ∀ w ∈ S \ interior S, f (ψ₀ w.ofLp) = B.c ∧ ψ₀ w.ofLp ∉ B.rightSphere p ∧
      ψ₀ w.ofLp ∉ B.leftSphere q := by
    intro w hw
    obtain ⟨hb, h1, h2⟩ := hfr w hw
    have hwN : w.ofLp ∈ N := hN (hband_mono hb)
    refine ⟨hcol.level _ hwN, ?_, ?_⟩
    · rw [hRS, hcol.memB _ hwN]
      intro h
      nlinarith
    · rw [hLS, hcol.memA _ hwN]
      intro h
      linarith
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    WithLp.toLp 2 ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)]
  have he_cont : Continuous e := by
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  have he_sph : ∀ θ, e θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro θ
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnsq]
    simp [e]
  have he_surj : ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ θ, e θ = w := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw2 : w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 = 1 := by rw [← hnsq, hw]; norm_num
    let ζ : ℂ := ⟨w.ofLp 0, w.ofLp 1⟩
    have hζ : ‖ζ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      simp only [ζ]; nlinarith
    have hζ0 : ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
    refine ⟨ζ.arg / (2 * Real.pi), ?_⟩
    have harg : 2 * Real.pi * (ζ.arg / (2 * Real.pi)) = ζ.arg := by
      field_simp
    ext i
    fin_cases i
    · simp [e, harg, Complex.cos_arg hζ0, hζ, ζ]
    · simp [e, harg, Complex.sin_arg, hζ, ζ]
  have he_per : ∀ θ, e (θ + 1) = e θ := by
    intro θ
    have h1 : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
    simp only [e, h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsymm : ∀ θ, h.symm (e θ) ∈ S \ interior S := by
    intro θ
    have : e θ ∈ h '' (S \ interior S) := by rw [hhf]; exact he_sph θ
    obtain ⟨w, hw, hwe⟩ := this
    rw [← hwe, Homeomorph.symm_apply_apply]
    exact hw
  let γ : ℝ → M := fun θ => ψ₀ (h.symm (e θ)).ofLp
  have hγc : Continuous γ := by
    refine hψc.comp_continuous ((PiLp.continuous_ofLp 2 _).comp
      (h.symm.continuous.comp he_cont)) fun θ => ?_
    exact hN (hband_mono (hfr _ (hsymm θ)).1)
  have hγY : ∀ θ, γ θ ∈ Y := by
    intro θ
    obtain ⟨h1, h2, h3⟩ := hfrψ _ (hsymm θ)
    exact hYmem _ h1 h2 h3
  have hγper : ∀ θ, γ (θ + 1) = γ θ := by
    intro θ
    simp only [γ, he_per]
  obtain ⟨F₀, hF₀c, hF₀Y, hF₀e⟩ := exists_disc_of_simplyConnected hY γ hγc hγY hγper
  have hbdry : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ S \ interior S →
      F₀ (h (WithLp.toLp 2 y)) = ψ₀ y := by
    intro y hy
    have hsph : h (WithLp.toLp 2 y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [← hhf]; exact mem_image_of_mem _ hy
    obtain ⟨θ, hθ⟩ := he_surj _ hsph
    have := hF₀e θ
    change F₀ (e θ) = γ θ at this
    rw [← hθ, this]
    simp only [γ, hθ, Homeomorph.symm_apply_apply, WithLp.ofLp_toLp]
  have hmapsS : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ S →
      h (WithLp.toLp 2 y) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro y hy
    rw [← hhc]; exact mem_image_of_mem _ hy
  let F : (Fin 2 → ℝ) → M := fun y =>
    if WithLp.toLp 2 y ∈ interior S then F₀ (h (WithLp.toLp 2 y)) else ψ₀ y
  have hFint : ∀ y : Fin 2 → ℝ, WithLp.toLp 2 y ∈ interior S → F y ∈ Y := by
    intro y hy
    simp only [F, hy, ↓reduceIte]
    exact hF₀Y (hmapsS y (interior_subset hy))
  have hFband : ∀ y ∈ whitneyBand (r / 2), F y = ψ₀ y := by
    intro y hy
    simp only [F, hband_out y hy, ↓reduceIte]
  have hA_closed : IsClosed (whitneyBand (r / 2)) := by
    have : whitneyBand (r / 2) = ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1}) ∩
        ({y | y 1 ≤ r / 2} ∪ {y | (1 - r / 2) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2}) := by
      ext y; simp [whitneyBand, whitneyHalf]
    rw [this]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) (IsClosed.union ?_ ?_)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le continuous_const (by fun_prop)
  have hB_closed : IsClosed {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} :=
    hS_closed.preimage (PiLp.continuous_toLp 2 _)
  have hcover : whitneyHalf ⊆ whitneyBand (r / 2) ∪ {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} := by
    intro y hy
    by_cases hin : WithLp.toLp 2 y ∈ interior S
    · exact Or.inr (show WithLp.toLp 2 y ∈ S from interior_subset hin)
    · exact Or.inl (hin_of y hy hin)
  have hFcA : ContinuousOn F (whitneyBand (r / 2)) :=
    (hψc.mono (hband_mono.trans hN)).congr hFband
  have hFcB : ContinuousOn F {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} := by
    have hG : ContinuousOn (fun y : Fin 2 → ℝ => F₀ (h (WithLp.toLp 2 y)))
        {y : Fin 2 → ℝ | WithLp.toLp 2 y ∈ S} :=
      hF₀c.comp (h.continuous.comp (PiLp.continuous_toLp 2 _)).continuousOn
        (fun y hy => hmapsS y hy)
    refine hG.congr fun y hy => ?_
    by_cases hin : WithLp.toLp 2 y ∈ interior S
    · simp only [F, hin, ↓reduceIte]
    · simp only [F, hin, ↓reduceIte]
      exact (hbdry y ⟨hy, hin⟩).symm
  refine ⟨F, ((hFcA.union_of_isClosed hFcB hA_closed hB_closed).mono hcover), ?_, hFband, ?_, ?_⟩
  · intro y hy
    by_cases hin : WithLp.toLp 2 y ∈ interior S
    · exact hYc _ (hFint y hin)
    · rw [hFband y (hin_of y hy hin)]
      exact hcol.level _ (hN (hband_mono (hin_of y hy hin)))
  · intro h2 y hy hyb
    have hin : WithLp.toLp 2 y ∈ interior S := by
      by_contra hin; exact hyb (hin_of y hy hin)
    exact hYR h2 _ (hFint y hin)
  · intro h3 y hy hyb
    have hin : WithLp.toLp 2 y ∈ interior S := by
      by_contra hin; exact hyb (hin_of y hy hin)
    exact hYL h3 _ (hFint y hin)

theorem exists_whitneyDisc (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1) (hne : w₁ ≠ w₂)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    Nonempty (B.D.WhitneyDisc B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε
      (B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)))
      (B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)))) := by
  classical
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hkp : (B.D.chart p hpc).k = ℓ := by
    rw [← (B.D.chart p hpc).hkidx]; exact (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hkq : (B.D.chart q hqc).k = ℓ + 1 := by
    rw [← (B.D.chart q hqc).hkidx]; exact (B.mem_upperIndexCriticalPoints.1 hq).2
  have hfp : f p = B.α := B.hP p hpc (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hfq : f q = B.β := B.hQ q hqc (B.mem_upperIndexCriticalPoints.1 hq).2
  have hv : B.D.sardValid B.ε p hqc hpc := B.sardValid hp hq
  have hc₁ : f p + B.ε < B.c := by rw [hfp]; exact B.hαc
  have hc₂ : B.c < f q - B.ε := by rw [hfq]; exact B.hcβ
  have htr' : B.D.isSardTransverse p hqc B.ε B.c hpc := by
    obtain ⟨_, _, h⟩ := htr
    exact h
  have hεR : ∀ x (hx : x ∈ B.crit), 2 * B.ε ≤ (B.D.chart x hx).R ^ 2 := by
    intro x hx
    have h1 := (B.D.hrm x hx).2
    have h2 := B.D.rm_pos x hx
    have h3 := B.hrm x hx
    have h4 : B.D.rm x hx ^ 2 ≤ (B.D.chart x hx).R ^ 2 := pow_le_pow_left₀ h2.le h1 2
    linarith [B.hε]
  obtain ⟨U₁, φ₁, hφ₁⟩ := GradientLikeStrip.exists_cornerChart hfs B.D hpc hqc hkp hkq h6 hℓ hℓn
    hv hc₁ hc₂ hw₁ htr'
  obtain ⟨U₂, φ₂, hφ₂⟩ := GradientLikeStrip.exists_cornerChart hfs B.D hpc hqc hkp hkq h6 hℓ hℓn
    hv hc₁ hc₂ hw₂ htr'
  obtain ⟨γA, γB, a₁, a₂, b₁, b₂, δ, harcs⟩ := GradientLikeStrip.exists_whitney_arcs hfs B.D
    hpc hqc hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hw₁ hw₂ hne (sardZeros_finite hf B hp hq htr) hφ₁ hφ₂
  obtain ⟨r, hr, hr4, N, ψ₀, hN, hcol⟩ := GradientLikeStrip.exists_whitneyCollar hfs B.D hpc hqc
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hφ₁ hφ₂ harcs
  obtain ⟨F, hF, hFc, hFψ, hFR, hFL⟩ :=
    exists_whitney_filling h6 hf B hℓ hℓn hp hq hr hr4 hN hcol hπ hπR hπL
  have hRS : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
    simp only [BlockConfig.rightSphere, hpc, ↓reduceDIte]
  have hLS : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
    simp only [BlockConfig.leftSphere, hqc, ↓reduceDIte]
  rw [hRS] at hFR
  rw [hLS] at hFL
  set SR := B.D.rightSphere p hpc B.ε B.c with hSR
  set SL := B.D.leftSphere q hqc B.ε B.c with hSL
  have hSRc : IsClosed SR := (B.D.isCompact_rightSphere p hpc (hεR p hpc) B.c).isClosed
  have hSLc : IsClosed SL := (B.D.isCompact_leftSphere q hqc (hεR q hqc) B.c).isClosed
  set O : Set M := {x | (ℓ = 2 → x ∉ SR) ∧ (ℓ + 3 = n → x ∉ SL)} with hOdef
  have hO : IsOpen O := by
    have e : O = {x | ℓ = 2 → x ∉ SR} ∩ {x | ℓ + 3 = n → x ∉ SL} := rfl
    rw [e]
    refine IsOpen.inter ?_ ?_
    · by_cases h : ℓ = 2
      · have e' : {x | ℓ = 2 → x ∉ SR} = SRᶜ := by
          ext x; simp [h]
        rw [e']; exact hSRc.isOpen_compl
      · have e' : {x | ℓ = 2 → x ∉ SR} = univ := by
          ext x; simp [h]
        rw [e']; exact isOpen_univ
    · by_cases h : ℓ + 3 = n
      · have e' : {x | ℓ + 3 = n → x ∉ SL} = SLᶜ := by
          ext x; simp [h]
        rw [e']; exact hSLc.isOpen_compl
      · have e' : {x | ℓ + 3 = n → x ∉ SL} = univ := by
          ext x; simp [h]
        rw [e']; exact isOpen_univ
  have hband : whitneyBand (r / 2) ⊆ whitneyBand r := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    rcases hy.2 with h | h
    · left; linarith
    · right
      have : (1 - r) ^ 2 ≤ (1 - r / 2) ^ 2 := by nlinarith
      linarith
  have hFO : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) → F y ∈ O := by
    intro y hy hy4
    have hy1 : r / 4 < y 1 := by
      by_contra h
      exact hy4 ⟨hy, Or.inl (not_lt.1 h)⟩
    have hy2 : y 0 ^ 2 + y 1 ^ 2 < (1 - r / 4) ^ 2 := by
      by_contra h
      exact hy4 ⟨hy, Or.inr (not_lt.1 h)⟩
    by_cases hb : y ∈ whitneyBand (r / 2)
    · rw [hFψ y hb]
      have hyN : y ∈ N := hN (hband hb)
      have hA : ψ₀ y ∉ SL := by
        intro hmem
        have := (hcol.memA y hyN).1 hmem
        linarith
      have hB : ψ₀ y ∉ SR := by
        intro hmem
        have := (hcol.memB y hyN).1 hmem
        have : (1 - r / 4) ^ 2 < 1 := by nlinarith
        linarith
      exact ⟨fun _ => hB, fun _ => hA⟩
    · exact ⟨fun h2 => hFR h2 y hy hb, fun h3 => hFL h3 y hy hb⟩
  set κ : ℝ := min (B.c - (B.α + B.ε)) (B.β - B.ε - B.c) with hκdef
  have hκ : 0 < κ := lt_min (by linarith [B.hαc]) (by linarith [B.hcβ])
  have hκ1 : κ ≤ B.c - (B.α + B.ε) := min_le_left _ _
  have hκ2 : κ ≤ B.β - B.ε - B.c := min_le_right _ _
  have hcκ : a ≤ B.c - κ ∧ B.c + κ ≤ b := by
    constructor
    · linarith [B.haα, B.hε]
    · linarith [B.hβb, B.hε]
  have hU : ∀ y, f y ∈ Icc (B.c - κ) (B.c + κ) → ∀ x hx, y ∉ B.D.smallBall x hx := by
    intro y hy x hx
    exact B.hlev y ⟨by linarith [hy.1], by linarith [hy.2]⟩ x hx
  obtain ⟨W₁, N', ψ₁, hW₁, hHW₁, hψ₁, hψ₁c, hN'o, hN', hN'N, hψ₁ψ₀, hψ₁O⟩ :=
    GradientLikeStrip.exists_whitney_smoothing hfs B.D hκ hcκ hU hr hcol.isOpen_N hN
      hcol.smooth hcol.level hF hFc hFψ hO hFO
  obtain ⟨W₂, N'', ψ, hW₂, hHW₂, hψ, hψc, hN''o, hN'', hN''N, hψψ₀, himm, hinj, havoid⟩ :=
    GradientLikeStrip.exists_whitney_embedding hfs B.D hpc hqc hkp hkq h6 hℓ hℓn hv hc₁ hc₂
      hr hr4 hN hcol hW₁ hHW₁ hψ₁ hψ₁c hN'o hN' hN'N hψ₁ψ₀
      (fun h3 y hy hy4 => (hψ₁O y hy hy4).2 h3) (fun h2 y hy hy4 => (hψ₁O y hy hy4).1 h2)
  exact GradientLikeStrip.whitneyDisc_of_embedding hfs B.D hpc hqc hv hr hr4 hN hcol hW₂ hHW₂ hψ
    hψc hN''o hN'' hN''N hψψ₀ himm hinj havoid

theorem exists_whitneyChart (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ)
    (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {p q : M} (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints)
    (htr : B.pairTransverse p q) {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hs₁ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₁ = 1)
    (hs₂ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₂ = -1)
    (hrm : ∀ x hx, B.D.rm x hx ^ 2 < B.c - B.α ∧ B.D.rm x hx ^ 2 < B.β - B.c)
    (hπ : SimplyConnectedSpace (f ⁻¹' {B.c}))
    (hπR : ℓ = 2 → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.rightSphere p))
    (hπL : ℓ + 3 = n → SimplyConnectedSpace ↥(f ⁻¹' {B.c} \ B.leftSphere q)) :
    ∃ η κ : ℝ, 0 < η ∧ ∃ Ch : B.D.CollarChart B.c κ, Ch.U = whitneyDom (n - 1) η ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.leftSphere q ↔ y ∈ whitneyA (n - 1) ℓ) ∧
      (∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.rightSphere p ↔ y ∈ whitneyB (n - 1) ℓ) ∧
      Ch.φ (whitneyPt (n - 1) (-1)) =
        B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
          ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)) ∧
      Ch.φ (whitneyPt (n - 1) 1) =
        B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
          ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)) := by
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hkp : (B.D.chart p hpc).k = ℓ := by
    rw [← (B.D.chart p hpc).hkidx]; exact (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hkq : (B.D.chart q hqc).k = ℓ + 1 := by
    rw [← (B.D.chart q hqc).hkidx]; exact (B.mem_upperIndexCriticalPoints.1 hq).2
  have hpα : f p = B.α := B.hP p hpc (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hqβ : f q = B.β := B.hQ q hqc (B.mem_upperIndexCriticalPoints.1 hq).2
  have hc₁ : f p + B.ε < B.c := by rw [hpα]; exact B.hαc
  have hc₂ : B.c < f q - B.ε := by rw [hqβ]; exact B.hcβ
  have hv : B.D.sardValid B.ε p hqc hpc := B.sardValid hp hq
  have hrm' : ∀ x hx, B.D.rm x hx ^ 2 < 2 * |f x - B.c| := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrm x hx
    have hsq := sq_nonneg (B.D.rm x hx)
    have hmin := B.hmin x hx
    rcases Nat.lt_or_ge (ℓ + 1) (morseIndex I f x) with hlt | hle
    · have hfx := B.hhigh x hx hlt
      rw [abs_of_pos (by linarith)]
      linarith
    · rcases Nat.eq_or_lt_of_le hmin with heq | hlt
      · have hfx := B.hP x hx heq.symm
        rw [hfx, abs_of_neg (by linarith [B.hαc, B.hε])]
        linarith
      · have heq : morseIndex I f x = ℓ + 1 := by omega
        have hfx := B.hQ x hx heq
        rw [hfx, abs_of_pos (by linarith [B.hcβ, B.hε])]
        linarith
  have hne : w₁ ≠ w₂ := by
    intro heq
    have h := hs₁
    rw [heq, hs₂] at h
    norm_num at h
  obtain ⟨Wd⟩ := B.exists_whitneyDisc h6 hf hℓ hℓn hp hq htr hw₁ hw₂ hne hπ hπR hπL
  obtain ⟨Ys, hframe, hA, hB⟩ := GradientLikeStrip.exists_whitneyFrame hf.smooth B.D hpc hqc
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hw₁ hw₂ hs₁ hs₂ Wd
  obtain ⟨η, κ, hη, Ch, hU, hAs, hBs, hx₁, hx₂⟩ := GradientLikeStrip.whitneyChart_of_frame
    hf.smooth B.D hpc hqc hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hrm' Wd Ys hframe hA hB
  have hL : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
    simp only [BlockConfig.leftSphere, hqc, ↓reduceDIte]
  have hR : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
    simp only [BlockConfig.rightSphere, hpc, ↓reduceDIte]
  refine ⟨η, κ, hη, Ch, hU, ?_, ?_, hx₁, hx₂⟩
  · rw [hL]; exact hAs
  · rw [hR]; exact hBs

theorem whitney_removes_pair (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) {p q : M}
    (hp : p ∈ B.lowerIndexCriticalPoints) (hq : q ∈ B.upperIndexCriticalPoints) (htr : B.pairTransverse p q)
    {w₁ w₂ : Fin (B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).k → ℝ}
    (hw₁ : w₁ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hw₂ : w₂ ∈ B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1)
    (hs₁ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₁ = 1)
    (hs₂ : B.D.sardSign p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 w₂ = -1)
    {η κ : ℝ} (hη : 0 < η) (Ch : B.D.CollarChart B.c κ) (hU : Ch.U = whitneyDom (n - 1) η)
    (hA : ∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.leftSphere q ↔ y ∈ whitneyA (n - 1) ℓ)
    (hB : ∀ y ∈ whitneyDom (n - 1) η, Ch.φ y ∈ B.rightSphere p ↔ y ∈ whitneyB (n - 1) ℓ)
    (hx₁ : Ch.φ (whitneyPt (n - 1) (-1)) =
      B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₁)))
    (hx₂ : Ch.φ (whitneyPt (n - 1) 1) =
      B.D.flow (f q - B.ε - B.c) ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).χ
        ((B.D.chart q (B.mem_upperIndexCriticalPoints.1 hq).1).sphereParam B.ε w₂)))
    {K : Set (Fin (n - 1) → ℝ)} (hK : IsCompact K) (hKU : K ⊆ whitneyDom (n - 1) η)
    {H₁ : (Fin (n - 1) → ℝ) → (Fin (n - 1) → ℝ)} (hH₁K : ∀ y, y ∉ K → H₁ y = y)
    (hH₁bij : Function.Bijective H₁)
    (hH₁ : ∀ y ∈ whitneyA (n - 1) ℓ, y ∈ whitneyDom (n - 1) η → H₁ y ∉ whitneyB (n - 1) ℓ)
    {Z : (x : M) → TangentSpace I x} (hZ : Ch.realizes K H₁ Z)
    (E : GradientLikeStrip I f a b B.crit) (hE : ∀ x, E.V x = B.D.V x + Z x)
    (hEchart : ∀ x hx, E.chart x hx = B.D.chart x hx) (hErm : ∀ x hx, E.rm x hx = B.D.rm x hx) :
    E.isSardTransverse p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 ∧
      E.sardCount p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 =
        B.D.sardCount p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1 ∧
      (E.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1).ncard + 2 =
        (B.D.sardZeros p (B.mem_upperIndexCriticalPoints.1 hq).1 B.ε B.c (B.mem_lowerIndexCriticalPoints.1 hp).1).ncard := by
  classical
  have _ := hErm
  have hpc : p ∈ B.crit := (B.mem_lowerIndexCriticalPoints.1 hp).1
  have hqc : q ∈ B.crit := (B.mem_upperIndexCriticalPoints.1 hq).1
  have hfs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := hf.smooth
  have hpα : f p = B.α := B.hP p hpc (B.mem_lowerIndexCriticalPoints.1 hp).2
  have hqβ : f q = B.β := B.hQ q hqc (B.mem_upperIndexCriticalPoints.1 hq).2
  have hε := B.hε
  have hαc := B.hαc
  have hcβ := B.hcβ
  have haα := B.haα
  have hβb := B.hβb
  have hεR : 2 * B.ε ≤ (B.D.chart q hqc).R ^ 2 := by
    have h1 := (B.D.hrm q hqc).2
    have h2 := B.D.rm_pos q hqc
    have h3 := B.hrm q hqc
    nlinarith
  have hεRp : 2 * B.ε ≤ (B.D.chart p hpc).R ^ 2 := by
    have h1 := (B.D.hrm p hpc).2
    have h2 := B.D.rm_pos p hpc
    have h3 := B.hrm p hpc
    nlinarith
  have hlevel : ∀ (x : M) (t : ℝ), f x ∈ Icc (B.α + B.ε) (B.β - B.ε) →
      f x - t ∈ Icc (B.α + B.ε) (B.β - B.ε) → f (B.D.flow t x) = f x - t := by
    intro x t hx hxt
    refine GradientLikeStrip.f_flow_eq_sub_of_levels (D := B.D) hfs
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hxt.1], by linarith [hxt.2]⟩
      (fun y hy => B.hlev y (Set.uIcc_subset_Icc hx hxt hy)) t right_mem_uIcc
  set T₁ : ℝ := f q - B.ε - B.c with hT₁
  set T₂ : ℝ := B.c - (f p + B.ε) with hT₂
  have hT₁0 : 0 < T₁ := by rw [hT₁, hqβ]; linarith
  have hT₂0 : 0 < T₂ := by rw [hT₂, hpα]; linarith
  set x₁ : (Fin (B.D.chart q hqc).k → ℝ) → M :=
    fun w => (B.D.chart q hqc).χ ((B.D.chart q hqc).sphereParam B.ε w) with hx₁def
  set z : (Fin (B.D.chart q hqc).k → ℝ) → M := fun w => B.D.flow T₁ (x₁ w) with hzdef
  have hfx₁ : ∀ w, w ≠ 0 → f (x₁ w) = f q - B.ε := fun w hw =>
    (B.D.chart q hqc).f_chart_of_mem_leftModelSphere hεR
      ((B.D.chart q hqc).sphereParam_mem_leftModelSphere hε.le hw)
  have hfz : ∀ w, w ≠ 0 → f (z w) = B.c := by
    intro w hw
    have h := hlevel (x₁ w) T₁ (by rw [hfx₁ w hw, hqβ]; constructor <;> linarith)
      (by rw [hfx₁ w hw, show f q - B.ε - T₁ = B.c by rw [hT₁]; ring]; constructor <;> linarith)
    change f (B.D.flow T₁ (x₁ w)) = B.c
    rw [h, hfx₁ w hw, hT₁]; ring
  have hLdef : ∀ w, B.D.landing p hqc B.ε B.c B.ε w = B.D.flow T₂ (z w) := fun w => rfl
  have hLS : ∀ w, w ≠ 0 → z w ∈ B.leftSphere q := by
    intro w hw
    have hL : B.leftSphere q = B.D.leftSphere q hqc B.ε B.c := by
      simp only [BlockConfig.leftSphere, hqc, ↓reduceDIte]
    rw [hL]
    exact ⟨x₁ w, ⟨_, (B.D.chart q hqc).sphereParam_mem_leftModelSphere hε.le hw, rfl⟩, rfl⟩
  have hRS : ∀ X, B.D.flow T₂ X ∈ (B.D.chart p hpc).χ '' (B.D.chart p hpc).rightModelSphere B.ε →
      X ∈ B.rightSphere p := by
    intro X hX
    have hR : B.rightSphere p = B.D.rightSphere p hpc B.ε B.c := by
      simp only [BlockConfig.rightSphere, hpc, ↓reduceDIte]
    rw [hR]
    refine ⟨_, hX, ?_⟩
    rw [GradientLikeStrip.flow_flow, show T₂ + (f p + B.ε - B.c) = 0 by rw [hT₂]; ring,
      GradientLikeStrip.flow_zero]
  have hright : ∀ X, X ∈ (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R} →
      f X = f p + B.ε → ModelField.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm X) = 0 →
      X ∈ (B.D.chart p hpc).χ '' (B.D.chart p hpc).rightModelSphere B.ε := by
    rintro _ ⟨y, hyR, rfl⟩ hfl hJ
    have hyR' : morseNorm n y < (B.D.chart p hpc).R := hyR
    rw [(B.D.chart p hpc).χ.left_inv ((B.D.chart p hpc).hsrc y hyR'.le)] at hJ
    rw [(B.D.chart p hpc).hnorm y hyR'.le] at hfl
    have hv : posPart (B.D.chart p hpc).hk y ≠ 0 :=
      ModelField.posPart_ne_zero_of_lt_nf _ (c := f p) (by rw [hfl]; linarith)
    have hu : negPart (B.D.chart p hpc).hk y = 0 := (ModelField.scaledNegativePart_eq_zero_iff _ hv).1 hJ
    have hn := ModelField.nf_sub_eq (B.D.chart p hpc).hk (f p) y
    rw [hfl, hu, norm_zero] at hn
    refine ⟨y, ⟨hu, ?_⟩, rfl⟩
    linarith
  have hfland : ∀ ζ, f ζ = B.c → f (B.D.flow T₂ ζ) = f p + B.ε := by
    intro ζ hζ
    rw [hlevel ζ T₂ (by rw [hζ]; constructor <;> linarith)
      (by rw [hζ, show B.c - T₂ = f p + B.ε by rw [hT₂]; ring, hpα]; constructor <;> linarith), hζ]
    rw [hT₂]; ring
  have hDzeroR : ∀ v, v ∈ B.D.sardDom p hqc B.ε B.c B.ε hpc →
      B.D.sardMap p hqc B.ε B.c B.ε hpc v = 0 →
      B.D.flow T₂ (z v) ∈ (B.D.chart p hpc).χ '' (B.D.chart p hpc).rightModelSphere B.ε := by
    rintro v ⟨hv0, hvL⟩ hS
    exact hright _ hvL (hfland _ (hfz v hv0)) hS
  obtain ⟨hw₁D, hw₁n, hw₁S⟩ := hw₁
  obtain ⟨hw₂D, hw₂n, hw₂S⟩ := hw₂
  have hw₁0 : w₁ ≠ 0 := hw₁D.1
  have hw₂0 : w₂ ≠ 0 := hw₂D.1
  have hx₁' : Ch.φ (whitneyPt (n - 1) (-1)) = z w₁ := hx₁
  have hx₂' : Ch.φ (whitneyPt (n - 1) 1) = z w₂ := hx₂
  have hcw : ∀ (σ : ℝ) (j : ℕ), 1 ≤ j → coordN (whitneyPt (n - 1) σ) j = 0 := by
    intro σ j hj
    unfold coordN whitneyPt
    split_ifs with h1 h2
    · simp at h2; omega
    · rfl
    · rfl
  have hcw0 : ∀ σ : ℝ, coordN (whitneyPt (n - 1) σ) 0 ^ 2 ≤ σ ^ 2 := by
    intro σ
    unfold coordN whitneyPt
    split_ifs with h1 h2
    · exact le_rfl
    · simp at h2
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hPdom : ∀ σ : ℝ, σ ^ 2 = 1 → whitneyPt (n - 1) σ ∈ whitneyDom (n - 1) η := by
    intro σ hσ
    refine ⟨?_, ?_, ?_⟩
    · rw [hcw σ 1 le_rfl]
      have := hcw0 σ
      nlinarith
    · rw [hcw σ 1 le_rfl]; linarith
    · intro j hj
      rw [hcw σ j (by omega), abs_zero]; exact hη
  have hP₁dom := hPdom (-1) (by norm_num)
  have hP₂dom := hPdom 1 (by norm_num)
  have hKU' : K ⊆ Ch.U := by rw [hU]; exact hKU
  have hP₁A : whitneyPt (n - 1) (-1) ∈ whitneyA (n - 1) ℓ :=
    (hA _ hP₁dom).1 (by rw [hx₁']; exact hLS w₁ hw₁0)
  have hP₂A : whitneyPt (n - 1) 1 ∈ whitneyA (n - 1) ℓ :=
    (hA _ hP₂dom).1 (by rw [hx₂']; exact hLS w₂ hw₂0)
  have hP₁B : whitneyPt (n - 1) (-1) ∈ whitneyB (n - 1) ℓ :=
    (hB _ hP₁dom).1 (by rw [hx₁']; exact hRS _ (hDzeroR w₁ hw₁D hw₁S))
  have hP₂B : whitneyPt (n - 1) 1 ∈ whitneyB (n - 1) ℓ :=
    (hB _ hP₂dom).1 (by rw [hx₂']; exact hRS _ (hDzeroR w₂ hw₂D hw₂S))
  have hP₁K : whitneyPt (n - 1) (-1) ∈ K := by
    by_contra h
    exact hH₁ _ hP₁A hP₁dom (by rw [hH₁K _ h]; exact hP₁B)
  have hP₂K : whitneyPt (n - 1) 1 ∈ K := by
    by_contra h
    exact hH₁ _ hP₂A hP₂dom (by rw [hH₁K _ h]; exact hP₂B)
  have hH₁KK : ∀ y ∈ K, H₁ y ∈ K := by
    intro y hy
    by_contra h
    have h' := hH₁K _ h
    rw [hH₁bij.1 h'] at h
    exact h hy
  have hmodel : ∀ x (hx : x ∈ B.crit) (y : Fin n → ℝ), morseNorm n y ^ 2 = 2 * B.ε →
      (B.D.chart x hx).χ y ∈ (B.D.chart x hx).χ '' {u | morseNorm n u < B.D.rm x hx} := by
    intro x hx y hy
    refine ⟨y, ?_, rfl⟩
    have h1 := B.hrm x hx
    have h2 := B.D.rm_pos x hx
    change morseNorm n y < B.D.rm x hx
    exact lt_of_pow_lt_pow_left₀ 2 h2.le (by rw [hy]; linarith)
  have hκ₁ : κ < T₁ := by
    by_contra h
    push Not at h
    refine Ch.avoid _ (by rw [hU]; exact hP₁dom) (-T₁) ⟨by linarith, by linarith⟩ q hqc ?_
    rw [hx₁', GradientLikeStrip.flow_neg_flow]
    exact hmodel q hqc _ ((B.D.chart q hqc).morseNorm_sq_of_mem_leftModelSphere
      ((B.D.chart q hqc).sphereParam_mem_leftModelSphere hε.le hw₁0))
  have hκ₂ : κ < T₂ := by
    by_contra h
    push Not at h
    refine Ch.avoid _ (by rw [hU]; exact hP₂dom) T₂ ⟨by linarith, h⟩ p hpc ?_
    rw [hx₂']
    obtain ⟨y, hy, hyeq⟩ := hDzeroR w₂ hw₂D hw₂S
    rw [← hyeq]
    exact hmodel p hpc y ((B.D.chart p hpc).morseNorm_sq_of_mem_rightModelSphere hy)
  have hκ := Ch.hκ
  have hsuppZ : ∀ x ∈ tsupport Z, f x ∈ Ioo (B.c - κ) (B.c + κ) := by
    intro x hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hZ.2.2.2.1 hx
    have hyc : f (Ch.φ y) = B.c := Ch.level y (hKU' hy)
    have hft := hlevel (Ch.φ y) t (by rw [hyc]; constructor <;> linarith)
      (by rw [hyc]; constructor <;> linarith [ht.1, ht.2, hpα, hqβ])
    change f (B.D.flow t (Ch.φ y)) ∈ Ioo (B.c - κ) (B.c + κ)
    rw [hft, hyc]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hfl1, hfl2⟩ := Ch.flow_of_realizes hfs hZ hKU' E hE
  have hbelow : ∀ u, f u ≤ B.c - κ → ∀ t, 0 ≤ t → E.flow t u = B.D.flow t u := by
    intro u hu t ht
    refine hfl1 u t fun s hs hsZ => ?_
    rw [min_eq_left ht, max_eq_right ht] at hs
    have h1 := GradientLikeStrip.f_flow_le (D := B.D) hfs u hs.1
    have h2 := hsuppZ _ hsZ
    linarith [h2.1]
  have habove : ∀ w, w ≠ 0 → E.flow (T₁ - κ) (x₁ w) = B.D.flow (-κ) (z w) := by
    intro w hw
    rw [hfl1 (x₁ w) (T₁ - κ) fun s hs hsZ => ?_]
    · change B.D.flow (T₁ - κ) (x₁ w) = B.D.flow (-κ) (B.D.flow T₁ (x₁ w))
      rw [GradientLikeStrip.flow_flow]; ring_nf
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hs
      have h1 := hlevel (x₁ w) s (by rw [hfx₁ w hw, hqβ]; constructor <;> linarith)
        (by rw [hfx₁ w hw]; constructor <;> linarith [hs.1, hs.2, hpα, hqβ])
      have h2 := hsuppZ _ hsZ
      rw [h1, hfx₁ w hw] at h2
      linarith [h2.2, hs.2]
  have hEsplit : ∀ w, E.flow T₂ (E.flow T₁ (x₁ w)) =
      E.flow (T₂ - κ) (E.flow (2 * κ) (E.flow (T₁ - κ) (x₁ w))) := by
    intro w
    simp only [GradientLikeStrip.flow_flow]
    ring_nf
  have hEout : ∀ w, w ≠ 0 → z w ∉ Ch.φ '' K →
      E.flow T₂ (E.flow T₁ (x₁ w)) = B.D.flow T₂ (z w) := by
    intro w hw hzK
    rw [hEsplit, habove w hw]
    have hlev' : f (B.D.flow (-κ) (z w)) = B.c + κ := by
      rw [hlevel (z w) (-κ) (by rw [hfz w hw]; constructor <;> linarith)
        (by rw [hfz w hw]; constructor <;> linarith [hpα, hqβ]), hfz w hw]; ring
    rw [hfl2 _ hlev' (by
      rintro ⟨_, ⟨y, hy, rfl⟩, hyz⟩
      exact hzK ⟨y, hy, B.D.flow_injective _ hyz⟩)]
    rw [GradientLikeStrip.flow_flow, show -κ + 2 * κ = κ by ring]
    have hlevκ : f (B.D.flow κ (z w)) = B.c - κ := by
      rw [hlevel (z w) κ (by rw [hfz w hw]; constructor <;> linarith)
        (by rw [hfz w hw]; constructor <;> linarith [hpα, hqβ]), hfz w hw]
    rw [hbelow _ hlevκ.le _ (by linarith), GradientLikeStrip.flow_flow]
    ring_nf
  have hEin : ∀ w, w ≠ 0 → ∀ y ∈ K, z w = Ch.φ y →
      E.flow T₂ (E.flow T₁ (x₁ w)) = B.D.flow T₂ (Ch.φ (H₁ y)) := by
    intro w hw y hy hzy
    rw [hEsplit, habove w hw, hzy, hZ.2.2.2.2 E hE y (hKU' hy)]
    have hyc : f (Ch.φ (H₁ y)) = B.c := Ch.level _ (hKU' (hH₁KK y hy))
    have hlevκ : f (B.D.flow κ (Ch.φ (H₁ y))) = B.c - κ := by
      rw [hlevel _ κ (by rw [hyc]; constructor <;> linarith)
        (by rw [hyc]; constructor <;> linarith [hpα, hqβ]), hyc]
    rw [hbelow _ hlevκ.le _ (by linarith), GradientLikeStrip.flow_flow]
    ring_nf
  have hAB : ∀ y, y ∈ whitneyA (n - 1) ℓ → y ∈ whitneyB (n - 1) ℓ →
      y = whitneyPt (n - 1) 1 ∨ y = whitneyPt (n - 1) (-1) := by
    rintro y ⟨hA1, hAj⟩ ⟨hB0, hBj⟩
    have hz : ∀ j, 1 ≤ j → coordN y j = 0 := by
      intro j hj
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · rw [show j = 1 by omega]; exact hA1
      · rcases Nat.lt_or_ge ℓ j with h3 | h3
        · exact hAj j (by omega)
        · exact hBj j h2 h3
    have hci : ∀ i : Fin (n - 1), coordN y i = y i := fun i => by simp [coordN, i.isLt]
    have h0 : coordN y 0 = 1 ∨ coordN y 0 = -1 := by
      rw [hA1] at hB0
      have : (coordN y 0 - 1) * (coordN y 0 + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hgen : ∀ σ : ℝ, coordN y 0 = σ → y = whitneyPt (n - 1) σ := by
      intro σ hσ
      funext i
      simp only [whitneyPt]
      split_ifs with hi
      · rw [← hci i, hi, hσ]
      · rw [← hci i, hz i (by omega)]
    rcases h0 with h | h
    · exact Or.inl (hgen 1 h)
    · exact Or.inr (hgen (-1) h)
  have hzinj : ∀ v v', v ≠ 0 → v' ≠ 0 → ‖v‖ = 1 → ‖v'‖ = 1 → z v = z v' → v = v' := by
    intro v v' hv hv' hn hn' h
    have h1 : x₁ v = x₁ v' := B.D.flow_injective T₁ h
    have h2 : (B.D.chart q hqc).sphereParam B.ε v = (B.D.chart q hqc).sphereParam B.ε v' :=
      (B.D.chart q hqc).χ.injOn
        ((B.D.chart q hqc).hsrc _ ((B.D.chart q hqc).morseNorm_sphereParam_le hε.le hεR hv))
        ((B.D.chart q hqc).hsrc _ ((B.D.chart q hqc).morseNorm_sphereParam_le hε.le hεR hv')) h1
    have h3 := congrArg (negPart (B.D.chart q hqc).hk) h2
    rw [(B.D.chart q hqc).negPart_sphereParam, (B.D.chart q hqc).negPart_sphereParam] at h3
    have hs : 0 < Real.sqrt (2 * B.ε) := Real.sqrt_pos.2 (by linarith)
    have hE0 : 0 < ‖(B.D.chart q hqc).toE v‖ :=
      norm_pos_iff.2 ((B.D.chart q hqc).toE_ne_zero hv)
    have hE0' : 0 < ‖(B.D.chart q hqc).toE v'‖ :=
      norm_pos_iff.2 ((B.D.chart q hqc).toE_ne_zero hv')
    set A := Real.sqrt (2 * B.ε) / ‖(B.D.chart q hqc).toE v‖ with hAdef
    set A' := Real.sqrt (2 * B.ε) / ‖(B.D.chart q hqc).toE v'‖ with hA'def
    have hA0 : 0 < A := div_pos hs hE0
    have hA0' : 0 < A' := div_pos hs hE0'
    have h4 : (B.D.chart q hqc).toE v' = (B.D.chart q hqc).toE ((A / A') • v) := by
      rw [(B.D.chart q hqc).toE_smul, div_eq_inv_mul, ← smul_smul, h3, smul_smul,
        inv_mul_cancel₀ hA0'.ne', one_smul]
    have h5 : v' = (A / A') • v :=
      (EuclideanSpace.equiv (Fin (B.D.chart q hqc).k) ℝ).symm.injective h4
    have h6 : A / A' = 1 := by
      have := congrArg norm h5
      rw [norm_smul, hn, hn', mul_one, Real.norm_eq_abs, abs_of_pos (div_pos hA0 hA0')] at this
      exact this.symm
    rw [h5, h6, one_smul]
  have hKc : IsClosed (Ch.φ '' K) := (hK.image_of_continuousOn (Ch.smooth.continuousOn.mono hKU')).isClosed
  set G : Set (Fin (B.D.chart q hqc).k → ℝ) := {v | v ≠ 0} ∩ z ⁻¹' (Ch.φ '' K)ᶜ with hGdef
  have hzc : ContinuousOn z {v | v ≠ 0} := by
    have h := (B.D.continuous_flow (-T₂)).comp_continuousOn
      (GradientLikeStrip.continuousOn_landing (D := B.D) (p := p) (c := B.c) (η := B.ε) hε.le hεR)
    refine h.congr fun v _ => ?_
    change B.D.flow T₁ (x₁ v) = B.D.flow (-T₂) (B.D.flow T₂ (z v))
    rw [GradientLikeStrip.flow_neg_flow]
  have hGo : IsOpen G := hzc.isOpen_inter_preimage isOpen_ne hKc.isOpen_compl
  set S := B.D.sardMap p hqc B.ε B.c B.ε hpc with hSdef
  set Dom := B.D.sardDom p hqc B.ε B.c B.ε hpc with hDomdef
  have hDomo : IsOpen Dom := GradientLikeStrip.isOpen_sardDom hε.le hεR
  set U₀ := Dom ∩ G with hU₀def
  have hU₀o : IsOpen U₀ := hDomo.inter hGo
  have hk : (E.chart q hqc).k = (B.D.chart q hqc).k := by rw [hEchart]
  have hl : (E.chart p hpc).k = (B.D.chart p hpc).k := by rw [hEchart]
  have hgenq : ∀ (d d' : MorseNormalChart I f q) (_ : d' = d) (hk : d'.k = d.k)
      (w : Fin d.k → ℝ), d'.χ (d'.sphereParam B.ε (w ∘ Fin.cast hk)) = d.χ (d.sphereParam B.ε w) ∧
        (w ∘ Fin.cast hk = 0 ↔ w = 0) := by
    intro d d' h hk w
    subst h
    exact ⟨rfl, Iff.rfl⟩
  have hgenp : ∀ (d d' : MorseNormalChart I f p) (_ : d' = d) (hl : d'.k = d.k) (X : M)
      (j : Fin d'.k), ModelField.scaledNegativePart d'.hk (d'.χ.symm X) j =
        ModelField.scaledNegativePart d.hk (d.χ.symm X) (Fin.cast hl j) := by
    intro d d' h hl X j
    subst h
    rfl
  have hball : (E.chart p hpc).χ '' {y | morseNorm n y < (E.chart p hpc).R} =
      (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R} := by rw [hEchart]
  have hEland : ∀ w, E.landing p hqc B.ε B.c B.ε (w ∘ Fin.cast hk) =
      E.flow T₂ (E.flow T₁ (x₁ w)) := by
    intro w
    unfold GradientLikeStrip.landing
    rw [(hgenq _ _ (hEchart q hqc) hk w).1]
  have hE0 : ∀ w, (w ∘ Fin.cast hk = 0 ↔ w = 0) := fun w => (hgenq _ _ (hEchart q hqc) hk w).2
  have hEmap : ∀ w (j : Fin (E.chart p hpc).k),
      (E.sardMap p hqc B.ε B.c B.ε hpc (w ∘ Fin.cast hk)) j =
        ModelField.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm (E.flow T₂ (E.flow T₁ (x₁ w))))
          (Fin.cast hl j) := by
    intro w j
    unfold GradientLikeStrip.sardMap
    rw [hEland w]
    exact hgenp _ _ (hEchart p hpc) hl _ j
  have hEdom : ∀ w, w ∘ Fin.cast hk ∈ E.sardDom p hqc B.ε B.c B.ε hpc ↔
      w ≠ 0 ∧ E.flow T₂ (E.flow T₁ (x₁ w)) ∈
        (B.D.chart p hpc).χ '' {y | morseNorm n y < (B.D.chart p hpc).R} := by
    intro w
    change (w ∘ Fin.cast hk ≠ 0 ∧ E.landing p hqc B.ε B.c B.ε (w ∘ Fin.cast hk) ∈
        (E.chart p hpc).χ '' {y | morseNorm n y < (E.chart p hpc).R}) ↔ _
    rw [hEland w, hball, Ne, hE0 w]
  have hJzero : ∀ (X : M), (∀ j : Fin (E.chart p hpc).k,
      ModelField.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm X) (Fin.cast hl j) = 0) ↔
      ModelField.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm X) = 0 := by
    intro X
    constructor
    · intro h
      ext i
      have := h (Fin.cast hl.symm i)
      simpa using this
    · intro h j
      rw [h]; rfl
  have hagreeG : ∀ v ∈ G, (v ∈ Dom ↔ v ∘ Fin.cast hk ∈ E.sardDom p hqc B.ε B.c B.ε hpc) ∧
      ∀ j, (E.sardMap p hqc B.ε B.c B.ε hpc (v ∘ Fin.cast hk)) j = (S v) (Fin.cast hl j) := by
    rintro v ⟨hv0, hvK⟩
    have hL := hEout v hv0 hvK
    refine ⟨?_, fun j => ?_⟩
    · rw [hEdom v, hL]
      exact ⟨fun h => ⟨hv0, h.2⟩, fun h => ⟨hv0, h.2⟩⟩
    · rw [hEmap v j, hL]
      rfl
  have hSz : ∀ v ∈ G, (E.sardMap p hqc B.ε B.c B.ε hpc (v ∘ Fin.cast hk) = 0 ↔ S v = 0) := by
    intro v hv
    have h := (hagreeG v hv).2
    constructor
    · intro h0
      ext i
      have := h (Fin.cast hl.symm i)
      rw [h0] at this
      simpa using this.symm
    · intro h0
      ext j
      rw [h j, h0]
      rfl
  have hEG : ∀ v, v ∘ Fin.cast hk ∈ E.sardDom p hqc B.ε B.c B.ε hpc →
      E.sardMap p hqc B.ε B.c B.ε hpc (v ∘ Fin.cast hk) = 0 → v ∈ G := by
    intro v hvD hvS
    obtain ⟨hv0, hvL⟩ := (hEdom v).1 hvD
    refine ⟨hv0, fun hvK => ?_⟩
    obtain ⟨y, hy, hyz⟩ := hvK
    have hL := hEin v hv0 y hy hyz.symm
    have hJ : ModelField.scaledNegativePart (B.D.chart p hpc).hk ((B.D.chart p hpc).χ.symm
        (B.D.flow T₂ (Ch.φ (H₁ y)))) = 0 := by
      rw [← hJzero, ← hL]
      intro j
      rw [← hEmap v j, hvS]
      rfl
    have hH₁y := hH₁KK y hy
    have hmem := hright _ (hL ▸ hvL) (hfland _ (Ch.level _ (hKU' hH₁y))) hJ
    have hyA : y ∈ whitneyA (n - 1) ℓ := (hA y (hKU hy)).1 (by rw [hyz]; exact hLS v hv0)
    exact hH₁ y hyA (hKU hy) ((hB _ (hKU hH₁y)).1 (hRS _ hmem))
  have hcd := SardData.congr_data hk hl hU₀o (S := S) (U := U₀)
    (S' := E.sardMap p hqc B.ε B.c B.ε hpc) (U' := E.sardDom p hqc B.ε B.c B.ε hpc)
    (fun w => ⟨fun h => ⟨(hagreeG w h.1.2).1.1 h.1.1, (hSz w h.1.2).2 h.2⟩,
      fun h => by
        have hG := hEG w h.1 h.2
        exact ⟨⟨(hagreeG w hG).1.2 h.1, hG⟩, (hSz w hG).1 h.2⟩⟩)
    (fun w hw _ => Filter.mem_of_superset (hU₀o.mem_nhds hw)
      (fun v hv => ⟨(hagreeG v hv.2).1.1 hv.1, (hagreeG v hv.2).2⟩))
  have hw₁Z : w₁ ∈ SardData.zeros S Dom := ⟨hw₁D, hw₁n, hw₁S⟩
  have hw₂Z : w₂ ∈ SardData.zeros S Dom := ⟨hw₂D, hw₂n, hw₂S⟩
  have hw₁K : z w₁ ∈ Ch.φ '' K := ⟨_, hP₁K, hx₁'⟩
  have hw₂K : z w₂ ∈ Ch.φ '' K := ⟨_, hP₂K, hx₂'⟩
  have hne : w₁ ≠ w₂ := by
    intro heq
    have h := hs₁
    rw [heq, hs₂] at h
    norm_num at h
  have hZset : SardData.zeros S U₀ = SardData.zeros S Dom \ {w₁, w₂} := by
    ext v
    constructor
    · rintro ⟨⟨hvD, hvG⟩, hvn, hvS⟩
      refine ⟨⟨hvD, hvn, hvS⟩, ?_⟩
      rintro (rfl | rfl)
      · exact hvG.2 hw₁K
      · exact hvG.2 hw₂K
    · rintro ⟨⟨hvD, hvn, hvS⟩, hvw⟩
      have hv0 : v ≠ 0 := hvD.1
      refine ⟨⟨hvD, hv0, fun hvK => ?_⟩, hvn, hvS⟩
      obtain ⟨y, hy, hyz⟩ := hvK
      have hyA : y ∈ whitneyA (n - 1) ℓ := (hA y (hKU hy)).1 (by rw [hyz]; exact hLS v hv0)
      have hyB : y ∈ whitneyB (n - 1) ℓ :=
        (hB y (hKU hy)).1 (by rw [hyz]; exact hRS _ (hDzeroR v hvD hvS))
      apply hvw
      rcases hAB y hyA hyB with rfl | rfl
      · right
        exact hzinj v w₂ hv0 hw₂0 hvn hw₂n (hyz.symm.trans hx₂')
      · left
        exact hzinj v w₁ hv0 hw₁0 hvn hw₁n (hyz.symm.trans hx₁')
  have hfin : (SardData.zeros S Dom).Finite := B.sardZeros_finite hf hp hq htr
  have hdecomp : SardData.zeros S Dom =
      insert w₁ (insert w₂ (SardData.zeros S Dom \ {w₁, w₂})) := by
    ext v
    simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · intro hv
      by_cases h1 : v = w₁
      · exact Or.inl h1
      · by_cases h2 : v = w₂
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hv, by rintro (h | h) <;> contradiction⟩)
    · rintro (rfl | rfl | ⟨hv, -⟩)
      · exact hw₁Z
      · exact hw₂Z
      · exact hv
  have hfin' : (SardData.zeros S Dom \ {w₁, w₂}).Finite := hfin.subset sdiff_subset
  have hn₂ : w₂ ∉ SardData.zeros S Dom \ {w₁, w₂} := fun h => h.2 (Or.inr rfl)
  have hn₁ : w₁ ∉ insert w₂ (SardData.zeros S Dom \ {w₁, w₂}) := by
    rintro (h | h)
    · exact hne h
    · exact h.2 (Or.inl rfl)
  obtain ⟨_, _, htr'⟩ := htr
  have htrS : SardData.transverse S Dom := htr'
  change SardData.transverse (E.sardMap p hqc B.ε B.c B.ε hpc) (E.sardDom p hqc B.ε B.c B.ε hpc) ∧
    SardData.count (E.sardMap p hqc B.ε B.c B.ε hpc) (E.sardDom p hqc B.ε B.c B.ε hpc) =
      SardData.count S Dom ∧
    (SardData.zeros (E.sardMap p hqc B.ε B.c B.ε hpc) (E.sardDom p hqc B.ε B.c B.ε hpc)).ncard + 2 =
      (SardData.zeros S Dom).ncard
  refine ⟨hcd.1.2 fun w hw hSw => htrS w hw.1 hSw, ?_, ?_⟩
  · rw [hcd.2.1]
    unfold SardData.count
    rw [hZset]
    conv_rhs => rw [hdecomp, finsum_mem_insert _ hn₁ (hfin'.insert w₂), finsum_mem_insert _ hn₂ hfin']
    have h1 : SardData.sign S w₁ = 1 := hs₁
    have h2 : SardData.sign S w₂ = -1 := hs₂
    rw [h1, h2]
    ring
  · rw [hcd.2.2, hZset]
    conv_rhs => rw [hdecomp, Set.ncard_insert_of_notMem hn₁ (hfin'.insert w₂),
      Set.ncard_insert_of_notMem hn₂ hfin']

end BlockConfig

end

end DifferentialGeometry.Topology
