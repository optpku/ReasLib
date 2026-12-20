/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.MatrixInfra.EYM
import ReasLib.Analysis.InnerProductSpace.Rayleigh
import ReasLib.Analysis.InnerProductSpace.SpectralSubspace
import ReasLib.Geometry.Euclidean.Angle.Projection
import ReasLib.Topology.MetricSpace.PairwiseSeparation

/-!
# Perturbation bounds for spectral data

Weyl's inequalities bound changes in ordered eigenvalues and singular values by the
operator norm of the perturbation. The Davis–Kahan estimates bound products of spectral
projections and the angles between corresponding eigenvectors under spectral gap hypotheses.
-/

open Module

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable [FiniteDimensional 𝕜 E]

/-- The operator norm is unchanged when reversing a linear-map subtraction. -/
theorem norm_toContinuousLinearMap_sub_rev (A B : E →ₗ[𝕜] F) :
    ‖(B - A).toContinuousLinearMap‖ = ‖(A - B).toContinuousLinearMap‖ := by
  have hneg : (B - A).toContinuousLinearMap = -(A - B).toContinuousLinearMap := by
    ext x
    simp [sub_eq_add_neg]
  rw [hneg, norm_neg]

variable [FiniteDimensional 𝕜 F]

namespace IsSymmetric

variable {A B : E →ₗ[𝕜] E}

/--
If the selected eigenvalues of `A` lie within distance `r` of `c`, while the selected
eigenvalues of `B` are at least distance `r + δ` from `c`, then the product of the corresponding
spectral projections satisfies `‖QP‖ ≤ ‖A - B‖ / δ`.
-/
theorem davisKahan_spectralProjection_centered {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {I J : Set ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r)
    (hJ : ∀ j : Fin n, hB.eigenvalues hn j ∈ J →
      r + δ ≤ |hB.eigenvalues hn j - c|) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by
  let P : E →L[𝕜] E := (hA.spectralProjection hn I).toContinuousLinearMap
  let Q : E →L[𝕜] E := (hB.spectralProjection hn J).toContinuousLinearMap
  let S : E →L[𝕜] E := Q.comp P
  let TA : E →L[𝕜] E :=
    (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap
  let TB : E →L[𝕜] E :=
    (B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap
  let H : E →L[𝕜] E := (B - A).toContinuousLinearMap
  have hgap_nonneg : 0 ≤ r + δ := add_nonneg hr hδ.le
  have hSrange : ∀ x : E, S x ∈ hB.spectralSubspace hn J := by
    intro x
    exact hB.spectralProjection_apply_mem hn J (P x)
  have hlower :
      (r + δ) * ‖S‖ ≤ ‖TB.comp S‖ := by
    simpa [TB] using
      hB.mul_norm_le_norm_shifted_comp_of_forall_mem_spectralSubspace
        hn hgap_nonneg hJ S hSrange
  have hHnorm : ‖H‖ = ‖(A - B).toContinuousLinearMap‖ := by
    simpa [H] using norm_toContinuousLinearMap_sub_rev A B
  have hHterm :
      ‖Q.comp (H.comp P)‖ ≤ ‖(A - B).toContinuousLinearMap‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro x
    have hQle : ‖Q ((H.comp P) x)‖ ≤ ‖(H.comp P) x‖ := by
      simpa [Q] using hB.norm_spectralProjection_apply_le hn J ((H.comp P) x)
    have hHle : ‖(H.comp P) x‖ ≤ ‖H‖ * ‖P x‖ := H.le_opNorm (P x)
    have hPle : ‖P x‖ ≤ ‖x‖ := by
      simpa [P] using hA.norm_spectralProjection_apply_le hn I x
    calc
      ‖(Q.comp (H.comp P)) x‖ = ‖Q ((H.comp P) x)‖ := rfl
      _ ≤ ‖(H.comp P) x‖ := hQle
      _ ≤ ‖H‖ * ‖P x‖ := hHle
      _ ≤ ‖H‖ * ‖x‖ := mul_le_mul_of_nonneg_left hPle (norm_nonneg H)
      _ = ‖(A - B).toContinuousLinearMap‖ * ‖x‖ := by rw [hHnorm]
  have hTAfactor : Q.comp (TA.comp P) = S.comp (TA.comp P) := by
    ext x
    have hxP : P x ∈ hA.spectralSubspace hn I := by
      simpa [P] using hA.spectralProjection_apply_mem hn I x
    have hTAmem :
        (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x) ∈
          hA.spectralSubspace hn I :=
      hA.shifted_apply_mem_spectralSubspace hn I c hxP
    have hfix :
        hA.spectralProjection hn I
            ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)) =
          (A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x) :=
      (hA.spectralProjection_eq_self_iff hn I).mpr hTAmem
    change
      Q ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)) =
        Q (hA.spectralProjection hn I
          ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)))
    exact congrArg Q hfix.symm
  have hTAop : ‖TA.comp P‖ ≤ r := by
    simpa [TA, P] using hA.norm_shifted_comp_spectralProjection_le hn hr hI
  have hTAterm :
      ‖Q.comp (TA.comp P)‖ ≤ r * ‖S‖ := by
    rw [hTAfactor]
    calc
      ‖S.comp (TA.comp P)‖ ≤ ‖S‖ * ‖TA.comp P‖ :=
        ContinuousLinearMap.opNorm_comp_le S (TA.comp P)
      _ ≤ ‖S‖ * r := mul_le_mul_of_nonneg_left hTAop (norm_nonneg S)
      _ = r * ‖S‖ := by ring
  have hdecomp :
      TB.comp S = Q.comp (H.comp P) + Q.comp (TA.comp P) := by
    ext x
    have hcommB := LinearMap.congr_fun
      (hB.shifted_comp_spectralProjection_eq_spectralProjection_comp_shifted hn J c)
      (P x)
    change
      (B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E))
          (hB.spectralProjection hn J (P x)) =
        hB.spectralProjection hn J
            ((B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x)) at hcommB
    change
      (B - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E))
          (hB.spectralProjection hn J (P x)) =
        hB.spectralProjection hn J ((B - A) (P x)) +
          hB.spectralProjection hn J
            ((A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (P x))
    rw [hcommB, ← map_add]
    congr 1
    simp [sub_eq_add_neg, add_assoc]
  have hupper :
      ‖TB.comp S‖ ≤ ‖(A - B).toContinuousLinearMap‖ + r * ‖S‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hHterm hTAterm)
  have hdeltaS : δ * ‖S‖ ≤ ‖(A - B).toContinuousLinearMap‖ := by
    nlinarith
  have htarget : ‖S‖ * δ ≤ ‖(A - B).toContinuousLinearMap‖ := by
    nlinarith
  have hmain := (le_div_iff₀ hδ).mpr htarget
  simpa [S, P, Q] using hmain

/--
The Davis–Kahan estimate for the spectral projections of `A` onto `[c - r, c + r]`
and of `B` onto any set `J` separated from the interval by a positive distance `δ`.
-/
theorem davisKahan_spectralProjection_closedInterval_hdp {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {J : Set ℝ} {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hsep : Set.SeparatedBy δ (Set.Icc (c - r) (c + r)) J) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn (Set.Icc (c - r) (c + r))).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by
  refine davisKahan_spectralProjection_centered (A := A) (B := B) (hA := hA) (hB := hB)
    (hn := hn) (I := Set.Icc (c - r) (c + r)) (J := J) (c := c) (r := r)
    (δ := δ) hr hδ ?_ ?_
  · intro i hi
    have h := (Set.mem_Icc_iff_abs_le (x := c)
      (y := hA.eigenvalues hn i) (z := r)).mpr hi
    simpa [abs_sub_comm] using h
  · intro j hj
    let y : ℝ := hB.eigenvalues hn j
    have hleft_mem : c - r ∈ Set.Icc (c - r) (c + r) := by
      constructor
      · rfl
      · linarith
    have hright_mem : c + r ∈ Set.Icc (c - r) (c + r) := by
      constructor
      · linarith
      · rfl
    have hleft_sep : δ ≤ |(c - r) - y| := hsep hleft_mem hj
    have hright_sep : δ ≤ |(c + r) - y| := hsep hright_mem hj
    by_cases hyleft : y < c - r
    · have hyc : |y - c| = c - y := by
        rw [abs_of_nonpos (sub_nonpos.mpr (hyleft.le.trans (sub_le_self c hr)))]
        ring
      have hleft_abs : |(c - r) - y| = (c - r) - y := by
        rw [abs_of_nonneg]
        exact sub_nonneg.mpr hyleft.le
      rw [hleft_abs] at hleft_sep
      rw [hyc]
      linarith
    · by_cases hyright : c + r < y
      · have hyc : |y - c| = y - c := by
          rw [abs_of_nonneg]
          exact sub_nonneg.mpr ((le_add_of_nonneg_right hr).trans hyright.le)
        have hright_abs : |(c + r) - y| = y - (c + r) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hyright.le)]
          ring
        rw [hright_abs] at hright_sep
        rw [hyc]
        linarith
      · have hyI : y ∈ Set.Icc (c - r) (c + r) :=
          ⟨le_of_not_gt hyleft, le_of_not_gt hyright⟩
        have hzero : δ ≤ |y - y| := hsep hyI hj
        simp at hzero
        nlinarith

/--
The Davis–Kahan inequality for spectral projections. If `I` and `J`
are `δ`-separated real sets and `I` is an interval, then the spectral projections onto the
eigenvectors with eigenvalues in `I` and `J` satisfy `‖QP‖ ≤ ‖A - B‖ / δ`.
-/
theorem davisKahan_spectralProjection_hdp {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {I J : Set ℝ} {δ : ℝ} (hI_interval : Set.OrdConnected I) (hδ : 0 < δ)
    (hsep : Set.SeparatedBy δ I J) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by
  classical
  let S : Finset ℝ :=
    (Finset.univ.filter fun i : Fin n => hA.eigenvalues hn i ∈ I).image
      (fun i : Fin n => hA.eigenvalues hn i)
  by_cases hS : S.Nonempty
  · let a : ℝ := S.min' hS
    let b : ℝ := S.max' hS
    have haS : a ∈ S := by
      simpa [a] using S.min'_mem hS
    have hbS : b ∈ S := by
      simpa [b] using S.max'_mem hS
    have haI : a ∈ I := by
      rcases Finset.mem_image.mp haS with ⟨i, hi, hia⟩
      rw [← hia]
      exact (Finset.mem_filter.mp hi).2
    have hbI : b ∈ I := by
      rcases Finset.mem_image.mp hbS with ⟨i, hi, hib⟩
      rw [← hib]
      exact (Finset.mem_filter.mp hi).2
    have hab : a ≤ b := by
      simpa [a, b] using S.min'_le_max' hS
    have hIcc_subset : Set.Icc a b ⊆ I :=
      hI_interval.out haI hbI
    have hr : 0 ≤ (b - a) / 2 := by
      nlinarith
    refine davisKahan_spectralProjection_centered (A := A) (B := B) (hA := hA)
      (hB := hB) (hn := hn) (I := I) (J := J) (c := (a + b) / 2)
      (r := (b - a) / 2) (δ := δ) hr hδ ?_ ?_
    · intro i hi
      have hiS : hA.eigenvalues hn i ∈ S := by
        exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
      have hai : a ≤ hA.eigenvalues hn i := by
        simpa [a] using S.min'_le (hA.eigenvalues hn i) hiS
      have hib : hA.eigenvalues hn i ≤ b := by
        simpa [b] using S.le_max' (hA.eigenvalues hn i) hiS
      rw [abs_le]
      constructor <;> nlinarith
    · intro j hj
      let y : ℝ := hB.eigenvalues hn j
      have hleft_sep : δ ≤ |a - y| := hsep haI hj
      have hright_sep : δ ≤ |b - y| := hsep hbI hj
      by_cases hyleft : y < a
      · have hyc : |y - (a + b) / 2| = (a + b) / 2 - y := by
          calc
            |y - (a + b) / 2| = -(y - (a + b) / 2) :=
              abs_of_nonpos (sub_nonpos.mpr (by nlinarith [hyleft.le, hab]))
            _ = (a + b) / 2 - y := by ring
        have hleft_abs : |a - y| = a - y := by
          exact abs_of_nonneg (sub_nonneg.mpr hyleft.le)
        rw [hleft_abs] at hleft_sep
        rw [hyc]
        nlinarith
      · by_cases hyright : b < y
        · have hyc : |y - (a + b) / 2| = y - (a + b) / 2 := by
            exact abs_of_nonneg (sub_nonneg.mpr (by nlinarith [hyright.le, hab]))
          have hright_abs : |b - y| = y - b := by
            calc
              |b - y| = -(b - y) := abs_of_nonpos (sub_nonpos.mpr hyright.le)
              _ = y - b := by ring
          rw [hright_abs] at hright_sep
          rw [hyc]
          nlinarith
        · have hyIcc : y ∈ Set.Icc a b := ⟨le_of_not_gt hyleft, le_of_not_gt hyright⟩
          have hyI : y ∈ I := hIcc_subset hyIcc
          have hzero : δ ≤ |y - y| := hsep hyI hj
          simp at hzero
          nlinarith
  · have hnot : ∀ i : Fin n, hA.eigenvalues hn i ∉ I := by
      intro i hi
      exact hS ⟨hA.eigenvalues hn i,
        Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩⟩
    have hsub : hA.spectralSubspace hn I = ⊥ :=
      hA.spectralSubspace_eq_bot_of_forall_eigenvalues_notMem hn hnot
    have hPzero : hA.spectralProjection hn I = 0 := by
      ext x
      simp [spectralProjection, hsub]
    have hcomp_zero :
        (hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap = 0 := by
      ext x
      simp [hPzero]
    rw [hcomp_zero, norm_zero]
    exact div_nonneg (norm_nonneg _) hδ.le

/--
One side of Weyl's eigenvalue inequality: the `i`th decreasing eigenvalue of `A` is at most
the corresponding eigenvalue of `B`, up to the operator norm of `A - B`.
-/
theorem eigenvalues_sub_le_opNorm {n : ℕ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    hA.eigenvalues hn i - hB.eigenvalues hn i ≤
      ‖(A - B).toContinuousLinearMap‖ := by
  let L : Submodule 𝕜 E := hA.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = i.1 + 1 := by
    simpa [L] using hA.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hbd :
      BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } =>
        minRayleighQuotientOn B (U : Submodule 𝕜 E)) := by
    refine ⟨‖B.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      omega
    obtain ⟨x, hx0U⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hUpos
    have hx0 : (x : E) ≠ 0 := by
      intro hx
      exact hx0U (Subtype.ext hx)
    calc
      minRayleighQuotientOn B (U : Submodule 𝕜 E) ≤ rayleighQuotient B (x : E) :=
        minRayleighQuotientOn_le_of_mem B x.property hx0
      _ ≤ ‖B.toContinuousLinearMap‖ := by
        rw [B.rayleighQuotient_toContinuousLinearMap (x : E)]
        exact le_trans (le_abs_self _)
          (B.toContinuousLinearMap.rayleighQuotient_le_norm (x : E))
  have hL_le_cf :
      minRayleighQuotientOn B L ≤ courantFischerMaxMin B (i.1 + 1) := by
    unfold courantFischerMaxMin
    exact le_ciSup hbd ⟨L, hLdim⟩
  have hA_le_min :
      hA.eigenvalues hn i - ‖(A - B).toContinuousLinearMap‖ ≤
        minRayleighQuotientOn B L := by
    have hLpos : 0 < finrank 𝕜 L := by
      rw [hLdim]
      omega
    obtain ⟨x0, hx0L⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hLpos
    have hx0 : (x0 : E) ≠ 0 := by
      intro h
      exact hx0L (Subtype.ext h)
    have hrange :
        (Set.range fun x : { x : L // (x : E) ≠ 0 } => rayleighQuotient B (x : E)).Nonempty :=
      ⟨_, ⟨⟨x0, hx0⟩, rfl⟩⟩
    unfold minRayleighQuotientOn
    refine (le_csInf_iff (bddBelow_range_rayleighQuotientOn B L) hrange).mpr ?_
    rintro _ ⟨x, rfl⟩
    have hxLeading :
        (x : E) ∈ hA.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) := x.val.property
    have hA_le_ray :
        hA.eigenvalues hn i ≤ rayleighQuotient A (x : E) :=
      hA.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace hn i hxLeading x.property
    have hpert := abs_rayleighQuotient_sub_le_opNorm A B (x : E)
    have hray :
        rayleighQuotient A (x : E) ≤
          rayleighQuotient B (x : E) + ‖(A - B).toContinuousLinearMap‖ := by
      nlinarith [le_of_abs_le hpert]
    nlinarith
  have hcf := hB.eigenvalues_eq_courantFischerMaxMin_succ hn i
  nlinarith

/-- The absolute difference of corresponding decreasingly ordered eigenvalues is bounded by
the operator norm of the difference of the two symmetric endomorphisms. -/
theorem abs_eigenvalues_sub_le_opNorm {n : ℕ} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    |hA.eigenvalues hn i - hB.eigenvalues hn i| ≤
      ‖(A - B).toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  constructor
  · exact hA.eigenvalues_sub_le_opNorm hB hn i
  · have h := hB.eigenvalues_sub_le_opNorm hA hn i
    rw [norm_toContinuousLinearMap_sub_rev A B] at h
    exact h

section RealDavisKahan

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {A0 B0 : V →ₗ[ℝ] V}

/--
Davis-Kahan eigenvector perturbation in projection form.  If the `k`th eigenvalue of `A` is
separated from all other eigenvalues by at least `δ`, then the component of `u_k(A)` orthogonal
to `v_k(B)` is bounded by `2 ‖A - B‖ / δ`.
-/
theorem davisKahan_eigenvector_projection_of_gap_le {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ≠ k →
      δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn i|) :
    ‖(((ℝ ∙ hB.eigenvectorBasis hn k)ᗮ).starProjection
        (hA.eigenvectorBasis hn k) : V)‖ ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by
  let eps : ℝ := ‖(A0 - B0).toContinuousLinearMap‖
  let u : V := hA.eigenvectorBasis hn k
  let v : V := hB.eigenvectorBasis hn k
  let K : Submodule ℝ V := ℝ ∙ v
  by_cases hlarge : δ ≤ 2 * eps
  · have hu_norm : ‖u‖ = 1 := by
      simp [u]
    have hproj_le_one : ‖Kᗮ.starProjection u‖ ≤ 1 := by
      exact (Submodule.norm_starProjection_apply_le (K := Kᗮ) u).trans_eq hu_norm
    have hone_le : 1 ≤ 2 * eps / δ := by
      exact (le_div_iff₀ hδ).mpr (by simpa using hlarge)
    simpa [eps, u, v, K] using hproj_le_one.trans hone_le
  · have hsmall : 2 * eps < δ := lt_of_not_ge hlarge
    have heps_lt_half : eps < δ / 2 := by nlinarith
    let lam : ℝ := hA.eigenvalues hn k
    let I : Set ℝ := {lam}
    let J : Set ℝ := {mu : ℝ | mu ≠ hB.eigenvalues hn k}
    have hB_distinct : ∀ j : Fin n, j ≠ k →
        hB.eigenvalues hn j ≠ hB.eigenvalues hn k := by
      intro j hjne hmu
      have hgap_j : δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn j| :=
        hgap j hjne
      have hwj : |hA.eigenvalues hn j - hB.eigenvalues hn j| ≤ eps := by
        simpa [eps] using hA.abs_eigenvalues_sub_le_opNorm hB hn j
      have hwk : |hA.eigenvalues hn k - hB.eigenvalues hn k| ≤ eps := by
        simpa [eps] using hA.abs_eigenvalues_sub_le_opNorm hB hn k
      have htri :
          |hA.eigenvalues hn k - hA.eigenvalues hn j| ≤
            |hA.eigenvalues hn k - hB.eigenvalues hn k| +
              |hA.eigenvalues hn j - hB.eigenvalues hn j| := by
        simpa [hmu, abs_sub_comm] using
          abs_sub_le (hA.eigenvalues hn k) (hB.eigenvalues hn k)
            (hA.eigenvalues hn j)
      nlinarith
    have hJdist : ∀ j : Fin n, hB.eigenvalues hn j ∈ J →
        δ / 2 ≤ |hB.eigenvalues hn j - lam| := by
      intro j hj
      have hjne : j ≠ k := by
        intro h
        exact hj (by simp [h])
      have hgap_j : δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn j| :=
        hgap j hjne
      have hwj : |hA.eigenvalues hn j - hB.eigenvalues hn j| ≤ eps := by
        simpa [eps] using hA.abs_eigenvalues_sub_le_opNorm hB hn j
      have htri :
          |hA.eigenvalues hn k - hA.eigenvalues hn j| ≤
            |hA.eigenvalues hn j - hB.eigenvalues hn j| +
              |hB.eigenvalues hn j - hA.eigenvalues hn k| := by
        have h := abs_sub_le (hA.eigenvalues hn k) (hB.eigenvalues hn j)
          (hA.eigenvalues hn j)
        simpa [abs_sub_comm, add_comm, add_left_comm, add_assoc] using h
      dsimp [lam]
      nlinarith
    have hIzero : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
        |hA.eigenvalues hn i - lam| ≤ 0 := by
      intro i hi
      rw [Set.mem_singleton_iff] at hi
      rw [hi, sub_self, abs_zero]
    have hproj_bound :
        ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ eps / (δ / 2) := by
      simpa [eps] using
        (davisKahan_spectralProjection_centered (A := A0) (B := B0)
          (hA := hA) (hB := hB) (hn := hn) (I := I) (J := J)
          (c := lam) (r := 0) (δ := δ / 2) (by norm_num) (half_pos hδ)
          hIzero (by simpa [zero_add] using hJdist))
    have hu_mem : u ∈ hA.spectralSubspace hn I := by
      exact hA.eigenvectorBasis_mem_spectralSubspace hn (by simp [I, lam])
    have hPu : hA.spectralProjection hn I u = u :=
      (hA.spectralProjection_eq_self_iff hn I).mpr hu_mem
    have hsubB : hB.spectralSubspace hn J = Kᗮ := by
      simpa [K, v, J] using
        hB.spectralSubspace_eq_orthogonal_span_eigenvectorBasis hn
          (I := J) (k := k) (by simp [J])
          (by
            intro j hjne
            exact hB_distinct j hjne)
    have hQeq : hB.spectralProjection hn J u = Kᗮ.starProjection u := by
      simp [spectralProjection, hsubB, K]
    have hcomp_apply :
        ((hB.spectralProjection hn J).toContinuousLinearMap.comp
          (hA.spectralProjection hn I).toContinuousLinearMap) u =
            hB.spectralProjection hn J u := by
      change hB.spectralProjection hn J (hA.spectralProjection hn I u) =
        hB.spectralProjection hn J u
      rw [hPu]
    have hu_norm : ‖u‖ = 1 := by
      simp [u]
    have happ_le :
        ‖hB.spectralProjection hn J u‖ ≤
          ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap‖ := by
      have hle :=
        ((hB.spectralProjection hn J).toContinuousLinearMap.comp
          (hA.spectralProjection hn I).toContinuousLinearMap).le_opNorm u
      rw [hcomp_apply] at hle
      simpa [hu_norm] using hle
    calc
      ‖Kᗮ.starProjection u‖ = ‖hB.spectralProjection hn J u‖ := by rw [hQeq]
      _ ≤ ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
            (hA.spectralProjection hn I).toContinuousLinearMap‖ := happ_le
      _ ≤ eps / (δ / 2) := hproj_bound
      _ = 2 * eps / δ := by
        field_simp [hδ.ne']

/-- Davis-Kahan eigenvector angle inequality under a lower-bound gap hypothesis. -/
theorem davisKahan_eigenvector_angle_of_gap_le {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i : Fin n, i ≠ k →
      δ ≤ |hA.eigenvalues hn k - hA.eigenvalues hn i|) :
    Real.sin (InnerProductGeometry.angle
        (hA.eigenvectorBasis hn k) (hB.eigenvectorBasis hn k)) ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by
  rw [sin_angle_eq_norm_orthogonal_starProjection_span_singleton]
  · exact hA.davisKahan_eigenvector_projection_of_gap_le hB hn k hδ hgap
  · simp
  · simp

/--
The sine of the angle between the `k`th eigenvectors is bounded by `2 ‖A₀ - B₀‖ / δ`,
where `δ > 0` is the attained minimum of the gaps `|λ_k(A₀) - λ_i(A₀)|` over `i ≠ k`.
-/
theorem davisKahan_eigenvector_angle_hdp {n : ℕ}
    (hA : A0.IsSymmetric) (hB : B0.IsSymmetric) (hn : finrank ℝ V = n)
    (k : Fin n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : IsLeast
      ((fun i : { i : Fin n // i ≠ k } =>
        |hA.eigenvalues hn k - hA.eigenvalues hn i.1|) '' Set.univ) δ) :
    Real.sin (InnerProductGeometry.angle
        (hA.eigenvectorBasis hn k) (hB.eigenvectorBasis hn k)) ≤
      2 * ‖(A0 - B0).toContinuousLinearMap‖ / δ := by
  exact hA.davisKahan_eigenvector_angle_of_gap_le hB hn k hδ fun i hi =>
    hgap.2 ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩

end RealDavisKahan

end IsSymmetric

/--
One side of Weyl's singular-value inequality: the `i`th decreasing singular value of `A` is at
most the corresponding singular value of `B`, up to the operator norm of `A - B`.
-/
theorem singularValues_sub_le_opNorm
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    A.singularValues i - B.singularValues i ≤ ‖(A - B).toContinuousLinearMap‖ := by
  obtain ⟨C, hCrank, hCerr, _⟩ :=
    eckartYoungMirsky_opNorm_rank_le_attained B hn i.2
  have hA_lower :
      A.singularValues i ≤ ‖(A - C).toContinuousLinearMap‖ :=
    eckartYoungMirsky_opNorm_lower_bound A C hn i.2 hCrank
  have htri :
      ‖(A - C).toContinuousLinearMap‖ ≤
        ‖(A - B).toContinuousLinearMap‖ + ‖(B - C).toContinuousLinearMap‖ := by
    have hdecomp :
        (A - C).toContinuousLinearMap =
          (A - B).toContinuousLinearMap + (B - C).toContinuousLinearMap := by
      ext x
      simp [sub_eq_add_neg, add_assoc]
    rw [hdecomp]
    exact norm_add_le _ _
  nlinarith

/-- The absolute difference of corresponding decreasingly ordered singular values is bounded by
the operator norm of the difference of the two linear maps. -/
theorem abs_singularValues_sub_le_opNorm
    (A B : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    |A.singularValues i - B.singularValues i| ≤ ‖(A - B).toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  constructor
  · exact singularValues_sub_le_opNorm A B hn i
  · have h := singularValues_sub_le_opNorm B A hn i
    rw [norm_toContinuousLinearMap_sub_rev A B] at h
    exact h

end LinearMap
