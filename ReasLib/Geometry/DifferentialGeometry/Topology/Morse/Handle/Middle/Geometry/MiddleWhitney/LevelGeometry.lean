/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Partners.GeneralPosition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# General position and flows in a regular level set

Dimension bounds on the bad parameters give a relative general position theorem for
maps of a two-dimensional domain. Level vector fields along arcs produce immersed
strips and allow prescribed directions near the endpoints.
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

def levelProj (i₀ : Fin n) (v : Fin n → ℝ) : Fin n → ℝ := v - v i₀ • Pi.single i₀ (1 : ℝ)

def isInjImmersionOn (I : ModelWithCorners ℝ (Fin n → ℝ) H) {m : ℕ} (ψ : (Fin m → ℝ) → M)
    (Q : Set (Fin m → ℝ)) : Prop :=
  (∀ y ∈ Q, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I ψ y)) ∧ InjOn ψ Q

theorem dimH_affine_zeros_le {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {S : Submodule ℝ F}
    {Z : Set E} (hZ : IsOpen Z) {Φ₀ : E → F} (hΦ₀ : ContDiffOn ℝ 1 Φ₀ Z)
    {L : E → P →L[ℝ] F} (hL : ContDiffOn ℝ 1 L Z)
    (hrange : ∀ z ∈ Z, LinearMap.range (L z : P →ₗ[ℝ] F) = S) :
    dimH {w : P | ∃ z ∈ Z, Φ₀ z + L z w = 0} ≤
      ((Module.finrank ℝ E + Module.finrank ℝ P - Module.finrank ℝ S : ℕ) : ENNReal) := by
  classical
  have key : ∀ z₀ ∈ Z, ∃ N ∈ 𝓝[Z] z₀, dimH {w : P | ∃ z ∈ N ∩ Z, Φ₀ z + L z w = 0} ≤
      ((Module.finrank ℝ E + Module.finrank ℝ P - Module.finrank ℝ S : ℕ) : ENNReal) := by
    intro z₀ hz₀
    obtain ⟨T, hT⟩ := S.exists_isCompl
    let π : F →L[ℝ] S := LinearMap.toContinuousLinearMap (S.projectionOnto T hT)
    have hπS : ∀ x : S, π (x : F) = x := fun x => Submodule.projectionOnto_apply_left hT x
    let K₀ : Submodule ℝ P := LinearMap.ker (L z₀ : P →ₗ[ℝ] F)
    obtain ⟨C, hC⟩ := K₀.exists_isCompl
    let A : E → C →L[ℝ] S := fun z => (π.comp (L z)).comp C.subtypeL
    have hA1 : ∀ z ∈ Z, ContDiffAt ℝ 1 A z := fun z hz =>
      (contDiffAt_const.clm_comp (hL.contDiffAt (hZ.mem_nhds hz))).clm_comp contDiffAt_const
    have hK₀ : Module.finrank ℝ K₀ + Module.finrank ℝ S = Module.finrank ℝ P := by
      have h := LinearMap.finrank_range_add_finrank_ker (L z₀ : P →ₗ[ℝ] F)
      rw [hrange z₀ hz₀] at h
      change Module.finrank ℝ S + Module.finrank ℝ K₀ = _ at h
      omega
    have hCd : Module.finrank ℝ C = Module.finrank ℝ S := by
      have h := Submodule.finrank_add_eq_of_isCompl hC
      omega
    have hAinj : Function.Injective (A z₀) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hmem : L z₀ (c : P) ∈ S := by
        rw [← hrange z₀ hz₀]; exact LinearMap.mem_range_self _ _
      have h1 : π (L z₀ (c : P)) = ⟨L z₀ (c : P), hmem⟩ := hπS ⟨_, hmem⟩
      have h2 : π (L z₀ (c : P)) = 0 := hc
      have h3 : L z₀ (c : P) = 0 := by
        have := h1.symm.trans h2
        simpa using congrArg Subtype.val this
      have hcK : (c : P) ∈ K₀ := h3
      have := hC.disjoint.le_bot ⟨hcK, c.2⟩
      exact Subtype.ext ((Submodule.mem_bot ℝ).1 this)
    let e₀ : C ≃L[ℝ] S :=
      (LinearMap.linearEquivOfInjective (A z₀ : C →ₗ[ℝ] S) hAinj hCd).toContinuousLinearEquiv
    have he₀ : (e₀ : C →L[ℝ] S) = A z₀ := by ext; rfl
    have hAc : ContinuousOn A Z := fun z hz => (hA1 z hz).continuousAt.continuousWithinAt
    let N : Set E := Z ∩ A ⁻¹' Set.range (ContinuousLinearEquiv.toContinuousLinearMap)
    have hNo : IsOpen N := hAc.isOpen_inter_preimage hZ ContinuousLinearEquiv.isOpen
    refine ⟨N, mem_nhdsWithin_of_mem_nhds (hNo.mem_nhds ⟨hz₀, e₀, he₀⟩), ?_⟩
    let ψ : E × K₀ → P := fun q =>
      (q.2 : P) - C.subtypeL ((A q.1).inverse (π (Φ₀ q.1 + L q.1 (q.2 : P))))
    have hsub : {w : P | ∃ z ∈ N ∩ Z, Φ₀ z + L z w = 0} ⊆ ψ '' (N ×ˢ Set.univ) := by
      rintro w ⟨z, ⟨hzN, -⟩, hw⟩
      have hwt : w ∈ K₀ ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.1 hwt
      refine ⟨(z, ⟨k, hk⟩), ⟨hzN, Set.mem_univ _⟩, ?_⟩
      obtain ⟨e, he⟩ := hzN.2
      have hAz : A z = (e : C →L[ℝ] S) := he.symm
      have hπ : π (Φ₀ z + L z k) = -(A z ⟨c, hc⟩) := by
        have h0 : Φ₀ z + L z k = -(L z c) := by
          rw [← hkc, map_add] at hw
          rw [eq_neg_iff_add_eq_zero, add_assoc]; exact hw
        rw [h0, map_neg]; rfl
      simp only [ψ]
      rw [hπ, hAz, ContinuousLinearMap.inverse_equiv]
      simp only [map_neg, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        sub_neg_eq_add]
      exact hkc
    have hlip : ∀ q ∈ N ×ˢ (Set.univ : Set K₀), ∃ K, ∃ t ∈ 𝓝[N ×ˢ Set.univ] q,
        LipschitzOnWith K ψ t := by
      rintro ⟨z, u⟩ ⟨hzN, -⟩
      obtain ⟨e, he⟩ := hzN.2
      have hz : z ∈ Z := hzN.1
      have hinv : ContDiffAt ℝ 1 (fun z => (A z).inverse) z := by
        have h := contDiffAt_map_inverse (n := 1) e
        have he' : (e : C →L[ℝ] S) = A z := he
        rw [he'] at h
        exact h.comp z (hA1 z hz)
      have hψ : ContDiffAt ℝ 1 ψ (z, u) := by
        have hsnd : ContDiffAt ℝ 1 (fun q : E × K₀ => (q.2 : P)) (z, u) :=
          (K₀.subtypeL.contDiff.comp contDiff_snd).contDiffAt
        have hΦ : ContDiffAt ℝ 1 (fun q : E × K₀ => Φ₀ q.1) (z, u) :=
          (hΦ₀.contDiffAt (hZ.mem_nhds hz)).comp (z, u) contDiffAt_fst
        have hLq : ContDiffAt ℝ 1 (fun q : E × K₀ => L q.1) (z, u) :=
          (hL.contDiffAt (hZ.mem_nhds hz)).comp (z, u) contDiffAt_fst
        have hIq : ContDiffAt ℝ 1 (fun q : E × K₀ => (A q.1).inverse) (z, u) :=
          hinv.comp (z, u) contDiffAt_fst
        exact hsnd.sub (contDiffAt_const.clm_apply
          (hIq.clm_apply (contDiffAt_const.clm_apply (hΦ.add (hLq.clm_apply hsnd)))))
      obtain ⟨K, t, ht, hK⟩ := hψ.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    calc dimH {w : P | ∃ z ∈ N ∩ Z, Φ₀ z + L z w = 0}
        ≤ dimH (ψ '' (N ×ˢ Set.univ)) := dimH_mono hsub
      _ ≤ dimH (N ×ˢ (Set.univ : Set K₀)) := dimH_image_le_of_locally_lipschitzOn hlip
      _ ≤ dimH (Set.univ : Set (E × K₀)) := dimH_mono (Set.subset_univ _)
      _ = ((Module.finrank ℝ (E × K₀) : ℕ) : ENNReal) := Real.dimH_univ_eq_finrank _
      _ = ((Module.finrank ℝ E + Module.finrank ℝ P - Module.finrank ℝ S : ℕ) : ENNReal) := by
        rw [Module.finrank_prod]
        congr 1
        omega
  choose! Nf hNf hdim using key
  obtain ⟨t, htZ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hNf
  calc dimH {w : P | ∃ z ∈ Z, Φ₀ z + L z w = 0}
      ≤ dimH (⋃ x ∈ t, {w : P | ∃ z ∈ Nf x ∩ Z, Φ₀ z + L z w = 0}) := by
        apply dimH_mono
        rintro w ⟨z, hz, hw⟩
        obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
        exact Set.mem_iUnion₂.2 ⟨x, hx, z, ⟨hzx, hz⟩, hw⟩
    _ = ⨆ x ∈ t, dimH {w : P | ∃ z ∈ Nf x ∩ Z, Φ₀ z + L z w = 0} := dimH_bUnion htc _
    _ ≤ _ := iSup₂_le fun x hx => hdim x (htZ hx)

theorem dimH_whitney_bad_params_lt (h6 : 6 ≤ n) (i₀ : Fin n) {Y A : Set (Fin 2 → ℝ)}
    (hY : IsOpen Y) (hA : IsOpen A) (hAY : A ⊆ Y) {G₀ : (Fin 2 → ℝ) → (Fin n → ℝ)}
    (hG₀ : ContDiffOn ℝ ∞ G₀ Y) {β : (Fin 2 → ℝ) → ℝ} (hβ : ContDiff ℝ ∞ β) (hβA : EqOn β 1 A)
    {d : ℕ} (hd : d + 3 < n) {ι : Type} [Countable ι] {U : ι → Set (Fin d → ℝ)}
    {g : ι → (Fin d → ℝ) → (Fin n → ℝ)} (hU : ∀ i, IsOpen (U i))
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) (U i)) :
    dimH ({w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ¬ Function.Injective
        (fderiv ℝ (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y)} ∪
      {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ∃ y' ∈ Y, y' ≠ y ∧
        G₀ y + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) =
          G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)} ∪
      {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ y ∈ A, ∃ i, ∃ u ∈ U i,
        G₀ y + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) = g i u}) <
      Module.finrank ℝ ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hG1 : ContDiffOn ℝ 1 G₀ Y := hG₀.of_le (by exact_mod_cast le_top)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by exact_mod_cast le_top)
  let ℓL : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.id ℝ (Fin n → ℝ) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).smulRight
      (Pi.single i₀ (1 : ℝ) : Fin n → ℝ)
  have hℓ : ∀ x, levelProj i₀ x = ℓL x := fun x => by
    simp [ℓL, levelProj]
  let S : Submodule ℝ (Fin n → ℝ) := LinearMap.range (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hS : n - 1 ≤ Module.finrank ℝ S := by
    have h := LinearMap.finrank_range_add_finrank_ker (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    have hker : LinearMap.ker (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≤
        ℝ ∙ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Submodule.mem_span_singleton]
      refine ⟨x i₀, ?_⟩
      have hx' : levelProj i₀ x = 0 := by rw [hℓ]; exact hx
      simp only [levelProj, sub_eq_zero] at hx'
      exact hx'.symm
    have h1 : Module.finrank ℝ (LinearMap.ker (ℓL : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ≤ 1 :=
      (Submodule.finrank_mono hker).trans (finrank_span_singleton (by simp)).le
    rw [Module.finrank_fin_fun] at h
    change Module.finrank ℝ S + _ = n at h
    omega
  let Mc : ℝ → (Fin 2 → ℝ) → ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    fun c c' => c • ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 2 → Fin n → ℝ) +
      ∑ k, c' k • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin n → ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin 2 → Fin n → ℝ))
  have hMc : ∀ c c' w, Mc c c' w = c • w.1 + ∑ k, c' k • w.2 k := by
    intro c c' w
    simp [Mc]
  have hrange : ∀ (c : ℝ) (c' : Fin 2 → ℝ), (c ≠ 0 ∨ c' ≠ 0) →
      LinearMap.range ((ℓL.comp (Mc c c') :
        ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) →L[ℝ] (Fin n → ℝ)) :
        ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) →ₗ[ℝ] (Fin n → ℝ)) = S := by
    intro c c' hc
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      exact ⟨Mc c c' w, rfl⟩
    · rintro _ ⟨x, rfl⟩
      rcases hc with hc | hc
      · refine ⟨(c⁻¹ • x, 0), ?_⟩
        simp [hMc, smul_smul, hc]
      · obtain ⟨k, hk⟩ : ∃ k, c' k ≠ 0 := by
          by_contra h
          push Not at h
          exact hc (funext h)
        refine ⟨(0, Pi.single k ((c' k)⁻¹ • x)), ?_⟩
        simp [hMc, Pi.single_apply, smul_smul, hk]
  have hLsmooth : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E → ℝ)
      (c' : E → Fin 2 → ℝ), ContDiff ℝ 1 c → ContDiff ℝ 1 c' →
      ContDiff ℝ 1 (fun z => ℓL.comp (Mc (c z) (c' z))) := by
    intro E _ _ c c' hc hc'
    refine contDiff_const.clm_comp ?_
    exact (hc.smul contDiff_const).add
      (ContDiff.sum fun k _ => ((contDiff_pi.1 hc') k).smul contDiff_const)
  have hP : Module.finrank ℝ ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) = 3 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp
    ring
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {Z : Set E}, IsOpen Z → ∀ {Φ₀ : E → (Fin n → ℝ)}, ContDiffOn ℝ 1 Φ₀ Z →
      ∀ {c : E → ℝ} {c' : E → Fin 2 → ℝ}, ContDiff ℝ 1 c → ContDiff ℝ 1 c' →
      (∀ z ∈ Z, c z ≠ 0 ∨ c' z ≠ 0) →
      dimH {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) | ∃ z ∈ Z,
        Φ₀ z + ℓL (Mc (c z) (c' z) w) = 0} ≤
        ((Module.finrank ℝ E + 2 * n + 1 : ℕ) : ENNReal) := by
    intro E _ _ _ Z hZ Φ₀ hΦ₀ c c' hc hc' hcc
    have h := dimH_affine_zeros_le (S := S) hZ hΦ₀ (hLsmooth c c' hc hc').contDiffOn
      (fun z hz => hrange _ _ (hcc z hz))
    refine h.trans ?_
    rw [hP]
    exact_mod_cast (by omega)
  have hE4 : Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) = 4 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
  have hEd : Module.finrank ℝ ((Fin 2 → ℝ) × (Fin d → ℝ)) = 2 + d := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  rw [hP, dimH_union, dimH_union, max_lt_iff, max_lt_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hD : ContDiffOn ℝ 1 (fderiv ℝ G₀) Y := hG₀.fderiv_of_isOpen hY (WithTop.coe_le_coe.2 le_top)
    have hΦ : ContDiffOn ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => fderiv ℝ G₀ z.1 z.2)
        (A ×ˢ {u | u ≠ 0}) :=
      (hD.comp contDiffOn_fst (fun z hz => hAY hz.1)).clm_apply contDiffOn_snd
    refine lt_of_le_of_lt (dimH_mono ?_) ((key (hA.prod isOpen_ne) hΦ (contDiff_const (c := (0 : ℝ))) contDiff_snd
      (fun z hz => Or.inr hz.2)).trans_lt ?_)
    · rintro w ⟨y, hy, hni⟩
      have hy' : y ∈ Y := hAY hy
      have hGd : DifferentiableAt ℝ G₀ y :=
        (hG1.differentiableOn one_ne_zero).differentiableAt (hY.mem_nhds hy')
      let T : (Fin 2 → ℝ) →L[ℝ] (Fin n → ℝ) :=
        ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).smulRight (ℓL (w.2 k))
      have hT : ∀ u, T u = ∑ k, u k • ℓL (w.2 k) := by
        intro u
        simp [T]
      have hev : (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) =ᶠ[𝓝 y]
          (fun y' => G₀ y' + (ℓL w.1 + T y')) := by
        filter_upwards [hA.mem_nhds hy] with y' hy''
        rw [hβA hy'', Pi.one_apply, one_smul, hℓ, map_add, map_sum, hT]
        simp [map_smul]
      have hfd : fderiv ℝ (fun y' => G₀ y' + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y =
          fderiv ℝ G₀ y + T := by
        rw [hev.fderiv_eq]
        exact (hGd.hasFDerivAt.add (T.hasFDerivAt.const_add _)).fderiv
      rw [hfd, injective_iff_map_eq_zero] at hni
      push Not at hni
      obtain ⟨u, hu, hu0⟩ := hni
      refine ⟨(y, u), ⟨hy, hu0⟩, ?_⟩
      rw [hMc]
      simp only [map_sum, map_smul, zero_smul, zero_add]
      rw [add_apply, hT] at hu
      simpa using hu
    · rw [hE4]
      exact_mod_cast (by omega)
  · have hZ : IsOpen {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ A ∧ z.2 ∈ Y ∧ z.2 ≠ z.1} :=
      (hA.preimage continuous_fst).inter
        ((hY.preimage continuous_snd).inter (isOpen_ne_fun continuous_snd continuous_fst))
    have hΦ : ContDiffOn ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => G₀ z.1 - G₀ z.2)
        {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ A ∧ z.2 ∈ Y ∧ z.2 ≠ z.1} :=
      (hG1.comp contDiffOn_fst (fun z hz => hAY hz.1)).sub
        (hG1.comp contDiffOn_snd (fun z hz => hz.2.1))
    have hc : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => β z.1 - β z.2) :=
      (hβ1.comp contDiff_fst).sub (hβ1.comp contDiff_snd)
    have hc' : ContDiff ℝ 1
        (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => β z.1 • z.1 - β z.2 • z.2) :=
      ((hβ1.comp contDiff_fst).smul contDiff_fst).sub ((hβ1.comp contDiff_snd).smul contDiff_snd)
    have hcc : ∀ z ∈ {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | z.1 ∈ A ∧ z.2 ∈ Y ∧ z.2 ≠ z.1},
        β z.1 - β z.2 ≠ 0 ∨ β z.1 • z.1 - β z.2 • z.2 ≠ 0 := by
      rintro z ⟨h1, h2, h3⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨ha, hb⟩ := hcon
      have hb1 : β z.1 = 1 := hβA h1
      have hb2 : β z.2 = 1 := by linarith [sub_eq_zero.1 ha]
      rw [hb1, hb2, one_smul, one_smul, sub_eq_zero] at hb
      exact h3 hb.symm
    refine lt_of_le_of_lt (dimH_mono ?_) ((key hZ hΦ hc hc' hcc).trans_lt ?_)
    · rintro w ⟨y, hy, y', hy', hne, heq⟩
      refine ⟨(y, y'), ⟨hy, hy', hne⟩, ?_⟩
      rw [hMc]
      rw [hℓ, hℓ] at heq
      simp only [map_add, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two] at heq ⊢
      linear_combination (norm := module) heq
    · rw [hE4]
      exact_mod_cast (by omega)
  · refine lt_of_le_of_lt (dimH_mono (t := ⋃ i, {w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) |
      ∃ z ∈ A ×ˢ U i, (G₀ z.1 - g i z.2) + ℓL (Mc (β z.1) (β z.1 • z.1) w) = 0}) ?_) ?_
    · rintro w ⟨y, hy, i, u, hu, heq⟩
      refine Set.mem_iUnion.2 ⟨i, (y, u), ⟨hy, hu⟩, ?_⟩
      rw [hMc]
      rw [hℓ] at heq
      simp only [map_add, map_smul, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two] at heq ⊢
      linear_combination (norm := module) heq
    · rw [dimH_iUnion]
      refine lt_of_le_of_lt (iSup_le fun i => key (hA.prod (hU i))
        ((hG1.comp contDiffOn_fst (fun z hz => hAY hz.1)).sub
          ((hg i).comp contDiffOn_snd (fun z hz => hz.2)))
        (hβ1.comp contDiff_fst) ((hβ1.comp contDiff_fst).smul contDiff_fst)
        (fun z hz => Or.inl (by rw [hβA hz.1]; exact one_ne_zero))) ?_
      rw [hEd]
      exact_mod_cast (by omega)

def frameVec {d r N : ℕ} (E : (Fin d → ℝ) → Fin r → (Fin N → ℝ)) (y : Fin d → ℝ)
    (c : Fin r → ℝ) : Fin N → ℝ :=
  ∑ k, c k • E y k

theorem exists_nonvanishing_path {s : ℕ} (hs : 2 ≤ s) {t₀ t₁ δ : ℝ} (hδ : 0 < δ)
    (ht : t₀ + δ < t₁ - δ) {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin s)}
    (he₁ : ContinuousOn e₁ (Icc t₀ (t₀ + δ))) (he₂ : ContinuousOn e₂ (Icc (t₁ - δ) t₁))
    (h₁ : ∀ t ∈ Icc t₀ (t₀ + δ), e₁ t ≠ 0) (h₂ : ∀ t ∈ Icc (t₁ - δ) t₁, e₂ t ≠ 0) :
    ∃ e : ℝ → EuclideanSpace ℝ (Fin s), ContinuousOn e (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, e t ≠ 0) ∧ EqOn e e₁ (Icc t₀ (t₀ + δ)) ∧ EqOn e e₂ (Icc (t₁ - δ) t₁) := by
  set a := t₀ + δ with ha
  set b := t₁ - δ with hb
  have hab : a < b := ht
  have hta : t₀ ≤ a := by rw [ha]; linarith
  have hbt : b ≤ t₁ := by rw [hb]; linarith
  have ha₁ : a ∈ Icc t₀ (t₀ + δ) := ⟨hta, le_rfl⟩
  have hb₂ : b ∈ Icc (t₁ - δ) t₁ := ⟨le_rfl, hbt⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin s)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    omega
  have hpc : IsPathConnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin s))) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have hjoin : JoinedIn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin s))) (e₁ a) (e₂ b) :=
    hpc.joinedIn _ (h₁ a ha₁) _ (h₂ b hb₂)
  set γ := hjoin.somePath with hγ
  have hγmem : ∀ u, γ u ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin s))) := hjoin.somePath_mem
  let g : ℝ → EuclideanSpace ℝ (Fin s) := fun t => γ.extend ((t - a) / (b - a))
  have hgc : Continuous g :=
    γ.continuous_extend.comp ((continuous_id.sub continuous_const).div_const _)
  have hga : g a = e₁ a := by
    simp only [g, sub_self, zero_div, Path.extend_zero]
  have hgb : g b = e₂ b := by
    simp only [g, div_self (sub_ne_zero.mpr hab.ne'), Path.extend_one]
  have hgne : ∀ t, g t ≠ 0 := by
    intro t
    simp only [g]
    rw [Path.extend]
    exact hγmem _
  refine ⟨fun t => if t ≤ a then e₁ t else if t ≤ b then g t else e₂ t, ?_, ?_, ?_, ?_⟩
  · have hI : Icc t₀ t₁ = (Icc t₀ a ∪ Icc a b) ∪ Icc b t₁ := by
      rw [Icc_union_Icc_eq_Icc hta hab.le, Icc_union_Icc_eq_Icc (hta.trans hab.le) hbt]
    rw [hI]
    refine ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc) ?_
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    · refine (he₁.mono (fun t ht => ⟨ht.1, ht.2⟩)).congr ?_
      intro t ht
      simp only [ite_eq_left ht.2]
    · refine hgc.continuousOn.congr ?_
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simp only [le_refl, ite_true, hga]
      · simp only [ite_eq_right (not_le.mpr h), ite_eq_left ht.2]
    · refine (he₂.mono (fun t ht => ⟨ht.1, ht.2⟩)).congr ?_
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simp only [ite_eq_right (not_le.mpr hab), le_refl, ite_true, hgb]
      · simp only [ite_eq_right (not_le.mpr (hab.trans h)), ite_eq_right (not_le.mpr h)]
  · intro t ht
    dsimp only
    split_ifs with h1 h2
    · exact h₁ t ⟨ht.1, h1⟩
    · exact hgne t
    · exact h₂ t ⟨(not_le.mp h2).le, ht.2⟩
  · intro t ht
    simp only [ite_eq_left ht.2]
  · intro t ht
    dsimp only
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      simp only [ite_eq_right (not_le.mpr hab), le_refl, ite_true, hgb]
    · simp only [ite_eq_right (not_le.mpr (hab.trans h)), ite_eq_right (not_le.mpr h)]

section WhitneyGeneric

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

omit [T2Space M] [I.Boundaryless] in
theorem eventually_locallyInjective_of_immersion {m : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    {Hf : (Fin m → ℝ) → P → M}
    (hH : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × P) I ∞ (fun q : (Fin m → ℝ) × P => Hf q.1 q.2)
      (W ×ˢ univ))
    {y₀ : Fin m → ℝ} (hy₀ : y₀ ∈ W)
    (himm : Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y => Hf y 0) y₀)) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 (0 : P), ∀ y ∈ Metric.ball y₀ δ,
      Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y' => Hf y' w) y) ∧
      ∀ y' ∈ Metric.ball y₀ δ, Hf y w = Hf y' w → y = y' := by
  classical
  set x₀ : M := Hf y₀ 0 with hx₀
  set Hf' : (Fin m → ℝ) × P → M := fun q => Hf q.1 q.2 with hHf'
  let F : (Fin m → ℝ) × P → (Fin n → ℝ) := fun q => extChartAt I x₀ (Hf q.1 q.2)
  let S : Set ((Fin m → ℝ) × P) := (W ×ˢ univ) ∩ Hf' ⁻¹' (chartAt H x₀).source
  have hWo : IsOpen (W ×ˢ (univ : Set P)) := hW.prod isOpen_univ
  have hSo : IsOpen S := hH.continuousOn.isOpen_inter_preimage hWo (chartAt H x₀).open_source
  have hFS : ContDiffOn ℝ ∞ F S := by
    have h1 : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × P) 𝓘(ℝ, Fin n → ℝ) ∞ F S :=
      (contMDiffOn_extChartAt (I := I) (x := x₀)).comp (hH.mono inter_subset_left)
        (fun q hq => hq.2)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hq₀ : ((y₀, (0 : P)) : (Fin m → ℝ) × P) ∈ S :=
    ⟨⟨hy₀, mem_univ _⟩, mem_chart_source H x₀⟩
  let D : (Fin m → ℝ) × P → (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fun q =>
    (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (Fin m → ℝ) P)
  have hDc : ContinuousAt D (y₀, 0) :=
    ((hFS.continuousOn_fderiv_of_isOpen hSo (by simp)).continuousAt
      (hSo.mem_nhds hq₀)).clm_comp continuousAt_const
  have hDer : ∀ y w, ((y, w) : (Fin m → ℝ) × P) ∈ S →
      HasFDerivAt (fun y' => F (y', w)) (D (y, w)) y := by
    intro y w hS
    have hd : DifferentiableAt ℝ F (y, w) :=
      ((hFS.differentiableOn (by simp)) _ hS).differentiableAt (hSo.mem_nhds hS)
    exact HasFDerivAt.comp (g := F) y hd.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) y w)
  have hmf : ∀ y w, ((y, w) : (Fin m → ℝ) × P) ∈ S →
      D (y, w) = (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y w)).comp
        (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y' => Hf y' w) y) := by
    intro y w hS
    have hat : ContMDiffAt 𝓘(ℝ, (Fin m → ℝ) × P) I ∞ Hf' (y, w) :=
      hH.contMDiffAt (hWo.mem_nhds hS.1)
    have hpair : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, (Fin m → ℝ) × P) ∞
        (fun y' : Fin m → ℝ => ((y', w) : (Fin m → ℝ) × P)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hg : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) I (fun y' => Hf y' w) y :=
      ((ContMDiffAt.comp y hat hpair.contMDiffAt).mdifferentiableAt (by simp))
    have hφ : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y w) :=
      mdifferentiableAt_extChartAt hS.2
    rw [← (hDer y w hS).fderiv]
    have hc := mfderiv_comp y hφ hg
    rw [mfderiv_eq_fderiv] at hc
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hc v
  set L := D (y₀, 0) with hL
  have hLinj : Function.Injective L := by
    rw [hL, hmf y₀ 0 hq₀]
    have hinv := isInvertible_mfderiv_extChartAt (I := I) (x := x₀) (y := x₀)
      (mem_extChartAt_source (I := I) x₀)
    obtain ⟨e, he⟩ := hinv
    have hAinj : Function.Injective
        (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y₀ 0)) := by
      rw [← he]; exact e.injective
    intro a b hab
    exact himm (hAinj hab)
  obtain ⟨K, hK0, hanti⟩ := (LinearMap.injective_iff_antilipschitz (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))).mp hLinj
  have hKpos : (0 : ℝ) < K := hK0
  have hK : ∀ v, ‖v‖ ≤ K * ‖L v‖ := by
    intro v
    have := hanti.le_mul_dist v 0
    simpa [dist_zero_right] using this
  set ε : ℝ := 1 / (2 * K) with hε
  have hεpos : 0 < ε := by positivity
  have hzero : ∀ v : Fin m → ℝ, ‖L v‖ ≤ ε * ‖v‖ → v = 0 := by
    intro v hv
    have h1 := hK v
    have h2 : (K : ℝ) * ‖L v‖ ≤ K * (ε * ‖v‖) := mul_le_mul_of_nonneg_left hv hKpos.le
    have h3 : (K : ℝ) * (ε * ‖v‖) = ‖v‖ / 2 := by
      rw [hε]; field_simp
    have h4 : ‖v‖ ≤ 0 := by linarith [norm_nonneg v]
    exact norm_le_zero_iff.mp h4
  have hev : ∀ᶠ q in 𝓝 ((y₀, (0 : P)) : (Fin m → ℝ) × P), q ∈ S ∧ ‖D q - L‖ < ε := by
    filter_upwards [hSo.mem_nhds hq₀, hDc (Metric.ball_mem_nhds L hεpos)] with q hq hq'
    exact ⟨hq, by simpa [dist_eq_norm] using hq'⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : P) hρ] with w hw
  have hmem : ∀ y ∈ Metric.ball y₀ ρ, ((y, w) : (Fin m → ℝ) × P) ∈ Metric.ball (y₀, (0 : P)) ρ := by
    intro y hy
    rw [← ball_prod_same]
    exact ⟨hy, hw⟩
  intro y hy
  obtain ⟨hyS, hyD⟩ := hball _ (hmem y hy)
  refine ⟨?_, ?_⟩
  · have hDinj : Function.Injective (D (y, w)) := by
      intro a b hab
      have hv : D (y, w) (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have : a - b = 0 := by
        apply hzero
        have : L (a - b) = (L - D (y, w)) (a - b) := by
          simp [hv]
        rw [this]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hyD.le (norm_nonneg _)
      exact sub_eq_zero.mp this
    have hc := hmf y w hyS
    intro a b hab
    apply hDinj
    exact (DFunLike.congr_fun hc a).trans ((congrArg
      (mfderiv I 𝓘(ℝ, Fin n → ℝ) (extChartAt I x₀) (Hf y w)) hab).trans
        (DFunLike.congr_fun hc b).symm)
  · intro y' hy' heq
    have hmv : ‖(F (y', w) - L y') - (F (y, w) - L y)‖ ≤ ε * ‖y' - y‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z => F (z, w) - L z) (f' := fun z => D (z, w) - L) ?_ ?_
        (convex_ball y₀ ρ) hy hy'
      · intro z hz
        exact ((hDer z w (hball _ (hmem z hz)).1).sub L.hasFDerivAt).hasFDerivWithinAt
      · intro z hz
        exact (hball _ (hmem z hz)).2.le
    have hFeq : F (y, w) = F (y', w) := by
      simp only [F]; rw [heq]
    have : y' - y = 0 := by
      apply hzero
      rw [map_sub]
      rw [hFeq] at hmv
      have : F (y', w) - L y' - (F (y', w) - L y) = -(L y' - L y) := by abel
      rw [this, norm_neg] at hmv
      exact hmv
    exact (sub_eq_zero.mp this).symm

omit [I.Boundaryless] in
theorem eventually_isInjImmersionOn {m : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {W : Set (Fin m → ℝ)} (hW : IsOpen W)
    {Hf : (Fin m → ℝ) → P → M}
    (hH : ContMDiffOn 𝓘(ℝ, (Fin m → ℝ) × P) I ∞ (fun q : (Fin m → ℝ) × P => Hf q.1 q.2)
      (W ×ˢ univ))
    {Q : Set (Fin m → ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hemb : isInjImmersionOn I (fun y => Hf y 0) Q) :
    ∀ᶠ w in 𝓝 (0 : P), isInjImmersionOn I (fun y => Hf y w) Q := by
  have hg : ∀ y ∈ W, ContinuousAt (fun q : (Fin m → ℝ) × P => Hf q.1 q.2) (y, 0) := by
    intro y hy
    exact hH.continuousOn.continuousAt (prod_mem_nhds (hW.mem_nhds hy) univ_mem)
  have key : ∀ x ∈ Q ×ˢ Q, ∀ᶠ z in 𝓝 ((0 : P), x),
      Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y => Hf y z.1) z.2.1) ∧
        (Hf z.2.1 z.1 = Hf z.2.2 z.1 → z.2.1 = z.2.2) := by
    rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    obtain ⟨δ, hδ, hev⟩ :=
      eventually_locallyInjective_of_immersion hW hH (hQW hy₁) (hemb.1 y₁ hy₁)
    have hball : ∀ᶠ x : (Fin m → ℝ) × (Fin m → ℝ) in 𝓝 (y₁, y₂),
        x.1 ∈ Metric.ball y₁ δ := by
      have : Metric.ball y₁ δ ∈ 𝓝 y₁ := Metric.ball_mem_nhds y₁ hδ
      exact (continuous_fst.continuousAt (x := (y₁, y₂))).preimage_mem_nhds this
    have h1 := hev.prod_mk hball
    rw [← nhds_prod_eq] at h1
    by_cases hyy : y₁ = y₂
    · subst hyy
      have hball2 : ∀ᶠ x : (Fin m → ℝ) × (Fin m → ℝ) in 𝓝 (y₁, y₁),
          x.2 ∈ Metric.ball y₁ δ := by
        have : Metric.ball y₁ δ ∈ 𝓝 y₁ := Metric.ball_mem_nhds y₁ hδ
        exact (continuous_snd.continuousAt (x := (y₁, y₁))).preimage_mem_nhds this
      have h2 := (Filter.Eventually.of_forall (fun _ => trivial) : ∀ᶠ _w in 𝓝 (0 : P), True).prod_mk hball2
      rw [← nhds_prod_eq] at h2
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨(hz1.1 z.2.1 hz1.2).1, fun heq => (hz1.1 z.2.1 hz1.2).2 z.2.2 hz2.2 heq⟩
    · have hc : ContinuousAt (fun z : P × ((Fin m → ℝ) × (Fin m → ℝ)) =>
          (Hf z.2.1 z.1, Hf z.2.2 z.1)) ((0 : P), (y₁, y₂)) := by
        refine ContinuousAt.prodMk ?_ ?_
        · exact (hg y₁ (hQW hy₁)).comp (x := ((0 : P), (y₁, y₂)))
            (f := fun z : P × ((Fin m → ℝ) × (Fin m → ℝ)) => (z.2.1, z.1)) (by fun_prop)
        · exact (hg y₂ (hQW hy₂)).comp (x := ((0 : P), (y₁, y₂)))
            (f := fun z : P × ((Fin m → ℝ) × (Fin m → ℝ)) => (z.2.2, z.1)) (by fun_prop)
      have hoff : (Hf y₁ 0, Hf y₂ 0) ∈ (Set.diagonal M)ᶜ := by
        intro h
        exact hyy (hemb.2 hy₁ hy₂ h)
      have h2 := hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hoff)
      filter_upwards [h1, h2] with z hz1 hz2
      refine ⟨(hz1.1 z.2.1 hz1.2).1, fun heq => ?_⟩
      exact absurd heq hz2
  have hall := (hQ.prod hQ).eventually_forall_of_forall_eventually
    (P := fun (w : P) (x : (Fin m → ℝ) × (Fin m → ℝ)) =>
      Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I (fun y => Hf y w) x.1) ∧
        (Hf x.1 w = Hf x.2 w → x.1 = x.2)) key
  filter_upwards [hall] with w hw
  refine ⟨fun y hy => (hw (y, y) ⟨hy, hy⟩).1, ?_⟩
  intro y hy y' hy' heq
  exact (hw (y, y') ⟨hy, hy'⟩).2 heq

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem exists_whitney_perturbation_family (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (Fin 2 → ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N)) (hNW : closure N ⊆ W)
    (hNψ : ∀ y ∈ closure N, h y ∈ ψ.target)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ (Hf : (Fin 2 → ℝ) → (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) → M) (β : (Fin 2 → ℝ) → ℝ)
      (A : Set (Fin 2 → ℝ)) (r : ℝ), 0 < r ∧
      ContMDiffOn 𝓘(ℝ, (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ))) I ∞
        (fun q : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) => Hf q.1 q.2) (W ×ˢ univ) ∧
      (∀ y, Hf y 0 = h y) ∧ (∀ y ∈ W, ∀ w, f (Hf y w) = c) ∧
      (∀ y w, y ∉ N → Hf y w = h y) ∧
      (∀ w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ), ‖w‖ < r → ∀ y ∈ W, (y, Hf y w) ∈ 𝒪) ∧
      (∀ w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ), ‖w‖ < r → ∀ y, h y ∈ ψ.target →
        Hf y w ∈ ψ.target ∧
        ψ.symm (Hf y w) = ψ.symm (h y) + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k)) ∧
      ContDiff ℝ ∞ β ∧ IsOpen A ∧ C ⊆ A ∧ A ⊆ N ∧ EqOn β 1 A ∧ (∀ y, y ∉ N → β y = 0) := by
  classical
  have _hf := hf
  obtain ⟨B, hBo, hCB, hBN⟩ := normal_exists_closure_subset hC.isClosed hN hCN
  obtain ⟨A, hAo, hCA, hAB⟩ := normal_exists_closure_subset hC.isClosed hBo hCB
  obtain ⟨β, hβ, -, hβ0, hβ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞))
    hBo.isClosed_compl (isClosed_closure (s := A))
    (Set.disjoint_left.mpr (fun x hx1 hx2 => hx1 (hAB hx2)))
  have hβO : ∀ y, y ∉ closure B → β y = 0 := fun y hy =>
    (hβ0 y).1 (fun hyB => hy (subset_closure hyB))
  have hβN : ∀ y, y ∉ N → β y = 0 := fun y hy => hβO y (fun hyB => hy (hBN hyB))
  have hβA : EqOn β 1 A := fun y hy => (hβ1 y).1 (subset_closure hy)
  have hAN : A ⊆ N := subset_closure.trans (hAB.trans (subset_closure.trans hBN))
  let Φ : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) → (Fin n → ℝ) :=
    fun p => ψ.symm (h p.1) + β p.1 • levelProj i₀ (p.2.1 + ∑ k, p.1 k • p.2.2 k)
  have hlp0 : ∀ x : Fin n → ℝ, levelProj i₀ x i₀ = 0 := by
    intro x
    simp [levelProj]
  have hΦ0 : ∀ y, Φ (y, 0) = ψ.symm (h y) := by
    intro y
    simp [Φ, levelProj]
  have hlp : ContDiff ℝ ∞ (levelProj i₀ : (Fin n → ℝ) → Fin n → ℝ) := by
    unfold levelProj
    exact contDiff_id.sub ((contDiff_apply ℝ (fun _ => ℝ) i₀).smul contDiff_const)
  have hL : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) =>
      levelProj i₀ (p.2.1 + ∑ k, p.1 k • p.2.2 k)) := by
    refine hlp.comp ?_
    refine (contDiff_fst.comp contDiff_snd).add ?_
    refine ContDiff.sum (fun k _ => ?_)
    exact ((contDiff_apply ℝ (fun _ => ℝ) k).comp contDiff_fst).smul
      ((contDiff_apply ℝ (fun _ => (Fin n → ℝ)) k).comp (contDiff_snd.comp contDiff_snd))
  set W' : Set (Fin 2 → ℝ) := W ∩ h ⁻¹' ψ.target with hW'_def
  have hW' : IsOpen W' := hsm.continuousOn.isOpen_inter_preimage hW ψ.open_target
  have hgd : ContDiffOn ℝ ∞ (fun y => ψ.symm (h y)) W' := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hψs.comp (hsm.mono inter_subset_left) (fun y hy => hy.2)
  have hΦ : ContDiffOn ℝ ∞ Φ (W' ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞
        (fun p : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) => ψ.symm (h p.1))
        (W' ×ˢ univ) := hgd.comp contDiff_fst.contDiffOn (fun p hp => hp.1)
    exact h1.add ((hβ.comp contDiff_fst).smul hL).contDiffOn
  let F : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) → (Fin 2 → ℝ) × M :=
    fun p => (p.1, ψ (Φ p))
  have hS1 : IsOpen ((W' ×ˢ univ) ∩ Φ ⁻¹' ψ.source) :=
    hΦ.continuousOn.isOpen_inter_preimage (hW'.prod isOpen_univ) ψ.open_source
  have hFc : ContinuousOn F ((W' ×ˢ univ) ∩ Φ ⁻¹' ψ.source) :=
    continuous_fst.continuousOn.prodMk
      (hψ.continuousOn.comp (hΦ.continuousOn.mono inter_subset_left) (fun p hp => hp.2))
  have hS : IsOpen (((W' ×ˢ univ) ∩ Φ ⁻¹' ψ.source) ∩ F ⁻¹' 𝒪) :=
    hFc.isOpen_inter_preimage hS1 h𝒪
  obtain ⟨u, v, -, hv, hNu, h0v, huv⟩ := generalized_tube_lemma hNc
    (isCompact_singleton (x := (0 : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ)))) hS (by
      rintro ⟨y, w⟩ ⟨hy, hw⟩
      rw [mem_singleton_iff] at hw
      subst hw
      have hyt := hNψ y hy
      refine ⟨⟨⟨⟨hNW hy, hyt⟩, trivial⟩, ?_⟩, ?_⟩
      · change Φ (y, 0) ∈ ψ.source
        rw [hΦ0]
        exact ψ.map_target hyt
      · change (y, ψ (Φ (y, 0))) ∈ 𝒪
        rw [hΦ0, ψ.right_inv hyt]
        exact hgraph y (hNW hy))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  let lam : ContDiffBump (0 : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) :=
    ⟨ε / 2, ε, by positivity, by linarith⟩
  let σ : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) → (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) :=
    fun w => lam w • w
  have hσc : ContDiff ℝ ∞ σ := (lam.contDiff (n := ⊤)).smul contDiff_id
  have hσ0 : σ 0 = 0 := smul_zero _
  have hσv : ∀ w, σ w ∈ v := by
    intro w
    by_cases hw : ‖w‖ < ε
    · apply hball
      rw [mem_ball_zero_iff]
      change ‖lam w • w‖ < ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg lam.nonneg]
      calc lam w * ‖w‖ ≤ 1 * ‖w‖ :=
            mul_le_mul_of_nonneg_right lam.le_one (norm_nonneg _)
        _ < ε := by rw [one_mul]; exact hw
    · have hl : lam w = 0 := by
        rw [← Function.notMem_support, lam.support_eq]
        intro hm
        exact hw (mem_ball_zero_iff.mp hm)
      change lam w • w ∈ v
      rw [hl, zero_smul]
      exact h0v rfl
  have hσr : ∀ w : (Fin n → ℝ) × (Fin 2 → Fin n → ℝ), ‖w‖ < ε / 2 → σ w = w := by
    intro w hw
    change lam w • w = w
    rw [lam.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hw.le), one_smul]
  have hSmem : ∀ y ∈ closure N, ∀ w, Φ (y, σ w) ∈ ψ.source ∧ (y, ψ (Φ (y, σ w))) ∈ 𝒪 :=
    fun y hy w => by
      have hm := huv (show (y, σ w) ∈ u ×ˢ v from ⟨hNu hy, hσv w⟩)
      exact ⟨hm.1.2, hm.2⟩
  have hsym0 : ∀ y ∈ W, h y ∈ ψ.target → ψ.symm (h y) i₀ = 0 := by
    intro y hy hyt
    have e := hψf _ (ψ.map_target hyt)
    rw [ψ.right_inv hyt, hlev y hy] at e
    linarith
  let Hf : (Fin 2 → ℝ) → (Fin n → ℝ) × (Fin 2 → Fin n → ℝ) → M :=
    fun y w => if y ∈ N then ψ (Φ (y, σ w)) else h y
  refine ⟨Hf, β, A, ε / 2, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, hβ, hAo, hCA, hAN, hβA, hβN⟩
  · rintro ⟨y, w⟩ ⟨hy, -⟩
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hyN : y ∈ N
    · have hs := (hSmem y (subset_closure hyN) w).1
      have hyW' : y ∈ W' := ⟨hNW (subset_closure hyN), hNψ y (subset_closure hyN)⟩
      have hGat : ContDiffAt ℝ ∞
          (fun q : (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)) => Φ (q.1, σ q.2))
          (y, w) := by
        have h1 : ContDiffAt ℝ ∞ Φ (y, σ w) :=
          hΦ.contDiffAt ((hW'.prod isOpen_univ).mem_nhds ⟨hyW', trivial⟩)
        exact h1.comp (y, w) (contDiff_fst.prodMk (hσc.comp contDiff_snd)).contDiffAt
      have hψat : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) I ∞ ψ (Φ (y, σ w)) :=
        hψ.contMDiffAt (ψ.open_source.mem_nhds hs)
      have hcomp := hψat.comp (y, w) (contMDiffAt_iff_contDiffAt.mpr hGat)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(hN.prod isOpen_univ).mem_nhds (show (y, w) ∈ N ×ˢ (univ : Set _) from
        ⟨hyN, trivial⟩)] with q hq
      simp only [Hf, hq.1, ↓reduceIte]
      rfl
    · have hyB : y ∉ closure B := fun hyB => hyN (hBN hyB)
      have hhat : ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) I ∞ h y := hsm.contMDiffAt (hW.mem_nhds hy)
      have hcomp := hhat.comp (y, w)
        (contMDiffAt_iff_contDiffAt.mpr
          (contDiff_fst (E := Fin 2 → ℝ) (F := (Fin n → ℝ) × (Fin 2 → Fin n → ℝ))).contDiffAt)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closure.isOpen_compl.prod isOpen_univ).mem_nhds
        (show (y, w) ∈ (closure B)ᶜ ×ˢ (univ : Set _) from ⟨hyB, trivial⟩)] with q hq
      by_cases hqN : q.1 ∈ N
      · simp only [Hf, hqN, ↓reduceIte, Function.comp]
        have hΦq : Φ (q.1, σ q.2) = ψ.symm (h q.1) := by
          simp only [Φ, hβO q.1 hq.1, zero_smul, add_zero]
        rw [hΦq, ψ.right_inv (hNψ q.1 (subset_closure hqN))]
      · simp only [Hf, hqN, ↓reduceIte, Function.comp]
  · intro y
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      rw [hσ0, hΦ0, ψ.right_inv (hNψ y (subset_closure hyN))]
    · simp only [Hf, hyN, ↓reduceIte]
  · intro y hy w
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      have hs := (hSmem y (subset_closure hyN) w).1
      rw [hψf _ hs]
      have hy0 := hsym0 y hy (hNψ y (subset_closure hyN))
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlp0, mul_zero, add_zero, hy0]
    · simp only [Hf, hyN, ↓reduceIte]
      exact hlev y hy
  · intro y w hy
    simp only [Hf, hy, ↓reduceIte]
  · intro w _ y hy
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      exact (hSmem y (subset_closure hyN) w).2
    · simp only [Hf, hyN, ↓reduceIte]
      exact hgraph y hy
  · intro w hw y hyt
    by_cases hyN : y ∈ N
    · simp only [Hf, hyN, ↓reduceIte]
      have hs := (hSmem y (subset_closure hyN) w).1
      rw [hσr w hw] at hs ⊢
      exact ⟨ψ.map_source hs, ψ.left_inv hs⟩
    · simp only [Hf, hyN, ↓reduceIte]
      exact ⟨hyt, by rw [hβN y hyN, zero_smul, add_zero]⟩

omit [I.Boundaryless] in
theorem exists_whitney_cell_step (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    {Q : Set (Fin 2 → ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ W) (hemb : isInjImmersionOn I h Q)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target)
    (hψf : ∀ y ∈ ψ.source, f (ψ y) = c + y i₀)
    {C N : Set (Fin 2 → ℝ)} (hC : IsCompact C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hNc : IsCompact (closure N)) (hNW : closure N ⊆ W)
    (hNψ : ∀ y ∈ closure N, h y ∈ ψ.target) {T : Set M} {d : ℕ}
    (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, y ∉ N → h' y = h y) ∧ (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧
      isInjImmersionOn I h' (Q ∪ C) ∧ ∀ y ∈ C, h' y ∉ T := by
  classical
  obtain ⟨Hf, β, A, r, hr, hH, hH0, hHlev, hHoff, hH𝒪, hHψ, hβ, hA, hCA, hAN, hβA, -⟩ :=
    exists_whitney_perturbation_family hf hW hsm hlev ψ i₀ hψ hψs hψf hC hN hCN hNc hNW hNψ h𝒪
      hgraph
  have hemb0 : isInjImmersionOn I (fun y => Hf y 0) Q := by
    have hfun : (fun y => Hf y 0) = h := funext hH0
    rw [hfun]
    exact hemb
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.eventually_nhds_iff_ball.1 (eventually_isInjImmersionOn hW hH hQ hQW hemb0)
  obtain ⟨ι, hι, U, g, hU, hg, hTcov⟩ := hT
  have hY : IsOpen (W ∩ h ⁻¹' ψ.target) :=
    hsm.continuousOn.isOpen_inter_preimage hW ψ.open_target
  have hG₀ : ContDiffOn ℝ ∞ (fun y => ψ.symm (h y)) (W ∩ h ⁻¹' ψ.target) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (ψ.symm ∘ h)
        (W ∩ h ⁻¹' ψ.target) :=
      hψs.comp (hsm.mono inter_subset_left) (fun y hy => hy.2)
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hAY : A ⊆ W ∩ h ⁻¹' ψ.target := fun y hy =>
    ⟨hNW (subset_closure (hAN hy)), hNψ y (subset_closure (hAN hy))⟩
  have hU' : ∀ i, IsOpen (U i ∩ g i ⁻¹' ψ.target) := fun i =>
    (hg i).continuousOn.isOpen_inter_preimage (hU i) ψ.open_target
  have hg' : ∀ i, ContDiffOn ℝ 1 (fun u => ψ.symm (g i u)) (U i ∩ g i ⁻¹' ψ.target) := by
    intro i
    have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin n → ℝ) 1 (ψ.symm ∘ g i)
        (U i ∩ g i ⁻¹' ψ.target) :=
      (hψs.of_le (by exact_mod_cast le_top)).comp ((hg i).mono inter_subset_left) (fun u hu => hu.2)
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hdim := dimH_whitney_bad_params_lt h6 i₀ hY hA hAY hG₀ hβ hβA hd hU' hg'
  obtain ⟨w, hwB, hwball⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open
    Metric.isOpen_ball (Metric.nonempty_ball.2 (lt_min hr hε))
  have hwn : ‖w‖ < min r ε := mem_ball_zero_iff.1 hwball
  have hwr : ‖w‖ < r := lt_of_lt_of_le hwn (min_le_left _ _)
  have hwQ : isInjImmersionOn I (fun y => Hf y w) Q :=
    hεsub w (mem_ball_zero_iff.2 (lt_of_lt_of_le hwn (min_le_right _ _)))
  have hwB1 : ∀ y ∈ A, Function.Injective (fderiv ℝ (fun y' => ψ.symm (h y') +
      β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y) := by
    intro y hy
    by_contra hni
    exact hwB (Or.inl (Or.inl ⟨y, hy, hni⟩))
  have hwB2 : ∀ y ∈ A, ∀ y' ∈ W ∩ h ⁻¹' ψ.target, y' ≠ y →
      ψ.symm (h y) + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) ≠
        ψ.symm (h y') + β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k) := by
    intro y hy y' hy' hne heq
    exact hwB (Or.inl (Or.inr ⟨y, hy, y', hy', hne, heq⟩))
  have hwB3 : ∀ y ∈ A, ∀ i, ∀ u ∈ U i ∩ g i ⁻¹' ψ.target,
      ψ.symm (h y) + β y • levelProj i₀ (w.1 + ∑ k, y k • w.2 k) ≠ ψ.symm (g i u) := by
    intro y hy i u hu heq
    exact hwB (Or.inr ⟨y, hy, i, u, hu, heq⟩)
  have hchart := fun y (hy : h y ∈ ψ.target) => hHψ w hwr y hy
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => Hf y w) W := by
    have hpair : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × ((Fin n → ℝ) × (Fin 2 → Fin n → ℝ)))
        ∞ (fun y : Fin 2 → ℝ => (y, w)) W :=
      contMDiffOn_iff_contDiffOn.2 ((contDiff_id.prodMk contDiff_const).contDiffOn)
    exact hH.comp hpair (fun y hy => ⟨hy, mem_univ _⟩)
  refine ⟨fun y => Hf y w, hsmooth, fun y hy => hHlev y hy w, fun y hy => hHoff y w hy,
    fun y hy => hH𝒪 w hwr y hy, ⟨?_, ?_⟩, ?_⟩
  · rintro y (hyQ | hyC)
    · exact hwQ.1 y hyQ
    · have hyA := hCA hyC
      have hyW : y ∈ W := (hAY hyA).1
      have hev : (ψ.symm ∘ fun y' => Hf y' w) =ᶠ[𝓝 y] (fun y' => ψ.symm (h y') +
          β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) := by
        filter_upwards [hA.mem_nhds hyA] with y' hy'
        exact (hchart y' (hAY hy').2).2
      have hHd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => Hf y' w) y :=
        (hsmooth.contMDiffAt (hW.mem_nhds hyW)).mdifferentiableAt (by simp)
      have hψd : MDifferentiableAt I 𝓘(ℝ, Fin n → ℝ) ψ.symm (Hf y w) :=
        (hψs.contMDiffAt (ψ.open_target.mem_nhds (hchart y (hAY hyA).2).1)).mdifferentiableAt
          (by simp)
      have hcomp := mfderiv_comp y hψd hHd
      have h2 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin n → ℝ) (ψ.symm ∘ fun y' => Hf y' w) y =
          fderiv ℝ (fun y' => ψ.symm (h y') +
            β y' • levelProj i₀ (w.1 + ∑ k, y' k • w.2 k)) y := by
        rw [mfderiv_eq_fderiv]
        exact hev.fderiv_eq
      rw [h2] at hcomp
      intro a b hab
      apply hwB1 y hyA
      rw [hcomp]
      exact congrArg (mfderiv I 𝓘(ℝ, Fin n → ℝ) ψ.symm (Hf y w)) hab
  · have key : ∀ y ∈ C, ∀ y' ∈ Q ∪ C, Hf y w = Hf y' w → y = y' := by
      intro y hyC y' hy' heq
      by_contra hne
      have hyA := hCA hyC
      have hy'W : y' ∈ W := hy'.elim (fun h' => hQW h') (fun h' => (hAY (hCA h')).1)
      obtain ⟨hmem, hφ⟩ := hchart y (hAY hyA).2
      by_cases ht : h y' ∈ ψ.target
      · obtain ⟨-, hφ'⟩ := hchart y' ht
        apply hwB2 y hyA y' ⟨hy'W, ht⟩ (fun e => hne e.symm)
        rw [← hφ, ← hφ', heq]
      · have hy'N : y' ∉ N := fun hN' => ht (hNψ y' (subset_closure hN'))
        rw [hHoff y' w hy'N] at heq
        exact ht (heq ▸ hmem)
    rintro y1 hy1 y2 hy2 heq
    rcases hy1 with hy1Q | hy1C
    · rcases hy2 with hy2Q | hy2C
      · exact hwQ.2 hy1Q hy2Q heq
      · exact (key y2 hy2C y1 (Or.inl hy1Q) heq.symm).symm
    · exact key y1 hy1C y2 hy2 heq
  · intro y hyC hyT
    obtain ⟨i, u, hu, hgu⟩ : ∃ i, ∃ u ∈ U i, g i u = Hf y w := by
      simpa only [mem_iUnion, mem_image] using hTcov hyT
    have hyA := hCA hyC
    obtain ⟨hmem, hφ⟩ := hchart y (hAY hyA).2
    apply hwB3 y hyA i u ⟨hu, show g i u ∈ ψ.target from hgu ▸ hmem⟩
    rw [← hφ, hgu]

omit [I.Boundaryless] in
theorem exists_whitney_cells (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {T : Set M} (hTc : IsClosed T) {d : ℕ} (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {m : ℕ} (C N : Fin m → Set (Fin 2 → ℝ))
    (ψ : Fin m → OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin m → Fin n)
    (hψ : ∀ j, ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ (ψ j) (ψ j).source)
    (hψs : ∀ j, ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ (ψ j).symm (ψ j).target)
    (hψf : ∀ j, ∀ y ∈ (ψ j).source, f (ψ j y) = c + y (i₀ j))
    (hC : ∀ j, IsCompact (C j)) (hN : ∀ j, IsOpen (N j)) (hCN : ∀ j, C j ⊆ N j)
    (hNc : ∀ j, IsCompact (closure (N j))) (hNW : ∀ j, closure (N j) ⊆ W)
    {h : (Fin 2 → ℝ) → M} (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W)
    (hlev : ∀ y ∈ W, f (h y) = c) {Q : Set (Fin 2 → ℝ)} (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hemb : isInjImmersionOn I h Q) {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪)
    (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪)
    (h𝒪ψ : ∀ j, ∀ p ∈ 𝒪, p.1 ∈ closure (N j) → p.2 ∈ (ψ j).target) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, (∀ j, y ∉ N j) → h' y = h y) ∧
      (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧ isInjImmersionOn I h' (Q ∪ ⋃ j, C j) ∧
      ∀ j, ∀ y ∈ C j, h' y ∉ T := by
  induction m generalizing h Q 𝒪 with
  | zero =>
    refine ⟨h, hsm, hlev, fun _ _ => rfl, hgraph, ?_, fun j => j.elim0⟩
    have hset : Q ∪ ⋃ j : Fin 0, C j = Q := by
      simp
    rw [hset]
    exact hemb
  | succ k ih =>
    have hNψ0 : ∀ y ∈ closure (N 0), h y ∈ (ψ 0).target := fun y hy =>
      h𝒪ψ 0 (y, h y) (hgraph y (hNW 0 hy)) hy
    obtain ⟨h₁, hsm₁, hlev₁, hout₁, hgraph₁, hemb₁, havoid₁⟩ :=
      exists_whitney_cell_step h6 hf hW hsm hlev hQ hQW hemb (ψ 0) (i₀ 0) (hψ 0) (hψs 0)
        (hψf 0) (hC 0) (hN 0) (hCN 0) (hNc 0) (hNW 0) hNψ0 hT hd h𝒪 hgraph
    have hC0W : C 0 ⊆ W := (hCN 0).trans (subset_closure.trans (hNW 0))
    set 𝒪' : Set ((Fin 2 → ℝ) × M) :=
      𝒪 ∩ (Prod.fst ⁻¹' (C 0)ᶜ ∪ Prod.snd ⁻¹' Tᶜ) with h𝒪'_def
    have h𝒪' : IsOpen 𝒪' :=
      h𝒪.inter (((hC 0).isClosed.isOpen_compl.preimage continuous_fst).union
        (hTc.isOpen_compl.preimage continuous_snd))
    have hgraph' : ∀ y ∈ W, (y, h₁ y) ∈ 𝒪' := by
      intro y hy
      refine ⟨hgraph₁ y hy, ?_⟩
      by_cases hyC : y ∈ C 0
      · exact Or.inr (havoid₁ y hyC)
      · exact Or.inl hyC
    have h𝒪ψ' : ∀ j : Fin k, ∀ p ∈ 𝒪', p.1 ∈ closure (N j.succ) → p.2 ∈ (ψ j.succ).target :=
      fun j p hp hp1 => h𝒪ψ j.succ p hp.1 hp1
    obtain ⟨h', hsm', hlev', hout', hgraph'', hemb', havoid'⟩ :=
      ih (fun j => C j.succ) (fun j => N j.succ) (fun j => ψ j.succ) (fun j => i₀ j.succ)
        (fun j => hψ j.succ) (fun j => hψs j.succ) (fun j => hψf j.succ) (fun j => hC j.succ)
        (fun j => hN j.succ) (fun j => hCN j.succ) (fun j => hNc j.succ) (fun j => hNW j.succ)
        hsm₁ hlev₁ (hQ.union (hC 0)) (union_subset hQW hC0W) hemb₁ h𝒪' hgraph' h𝒪ψ'
    refine ⟨h', hsm', hlev', ?_, fun y hy => (hgraph'' y hy).1, ?_, ?_⟩
    · intro y hy
      rw [hout' y (fun j => hy j.succ)]
      exact hout₁ y (hy 0)
    · have hsub : Q ∪ ⋃ j : Fin (k + 1), C j ⊆ (Q ∪ C 0) ∪ ⋃ j : Fin k, C j.succ := by
        intro y hy
        rcases hy with hy | hy
        · exact Or.inl (Or.inl hy)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
          cases j using Fin.cases with
          | zero => exact Or.inl (Or.inr hj)
          | succ j => exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
      exact ⟨fun y hy => hemb'.1 y (hsub hy), hemb'.2.mono hsub⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        intro y hy
        have hmem := (hgraph'' y (hC0W hy)).2
        rcases hmem with hm | hm
        · exact absurd hy hm
        · exact hm
      | succ j => exact havoid' j

theorem exists_whitney_generic_position (h6 : 6 ≤ n) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ}
    {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {h : (Fin 2 → ℝ) → M}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h W) (hlev : ∀ y ∈ W, f (h y) = c)
    (hreg : ∀ y ∈ W, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f (h y)) {Q K U : Set (Fin 2 → ℝ)} (hQ : IsCompact Q)
    (hQW : Q ⊆ W) (hemb : isInjImmersionOn I h Q) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hUW : U ⊆ W) {T : Set M} (hTc : IsClosed T) {d : ℕ}
    (hT : IndexOnePartner.isThin I d T) (hd : d + 3 < n)
    {𝒪 : Set ((Fin 2 → ℝ) × M)} (h𝒪 : IsOpen 𝒪) (hgraph : ∀ y ∈ W, (y, h y) ∈ 𝒪) :
    ∃ h' : (Fin 2 → ℝ) → M, ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ h' W ∧
      (∀ y ∈ W, f (h' y) = c) ∧ (∀ y, y ∉ U → h' y = h y) ∧ (∀ y ∈ W, (y, h' y) ∈ 𝒪) ∧
      isInjImmersionOn I h' (Q ∪ K) ∧ ∀ y ∈ K, h' y ∉ T := by
  classical
  have hch : ∀ y : Fin 2 → ℝ, y ∈ U → ∃ (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n),
      h y ∈ ψ.target ∧ ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source ∧
      ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target ∧
      ∀ z ∈ ψ.source, f (ψ z) = c + z i₀ := by
    intro y hy
    obtain ⟨ψ, i₀, r, hr, hball, hψ0, hψ, hψs, hψf⟩ :=
      IndexOnePartner.exists_levelChart hf (hreg y (hUW hy))
    refine ⟨ψ, i₀, ?_, hψ, hψs, ?_⟩
    · rw [← hψ0]
      exact ψ.map_source (hball (Metric.mem_ball_self hr))
    · intro z hz
      rw [hψf z hz, hlev y (hUW hy)]
  choose ψf i₀f hψft hψf hψfs hψff using hch
  have hcontU : ContinuousOn h U := (hsm.continuousOn).mono hUW
  let G : (Fin 2 → ℝ) → Set (Fin 2 → ℝ) := fun y =>
    if hy : y ∈ U then U ∩ h ⁻¹' (ψf y hy).target else univ
  have hG : ∀ y, IsOpen (G y) ∧ y ∈ G y := by
    intro y
    by_cases hy : y ∈ U
    · simp only [G, hy, ↓reduceDIte]
      exact ⟨hcontU.isOpen_inter_preimage hU (ψf y hy).open_target, hy, hψft y hy⟩
    · simp only [G, hy, ↓reduceDIte]
      exact ⟨isOpen_univ, mem_univ _⟩
  obtain ⟨m, C, N, x, hC, hN, hCN, hNc, hNU, hNG, -, hxK, hKC⟩ :=
    IndexOnePartner.exists_small_cells (F := id) continuous_id G hG hK hU hKU one_pos
  have hxU : ∀ j, x j ∈ U := by
    intro j
    obtain ⟨z, hz, hzx⟩ := hxK j
    rw [← hzx]
    exact hKU hz.1
  have hNG' : ∀ j, closure (N j) ⊆ U ∩ h ⁻¹' (ψf (x j) (hxU j)).target := by
    intro j z hz
    have h1 := hNG j (mem_image_of_mem id hz)
    simp only [G, hxU j, ↓reduceDIte, id] at h1
    exact h1
  let 𝒪' : Set ((Fin 2 → ℝ) × M) :=
    𝒪 ∩ ⋂ j, {p | p.1 ∈ closure (N j) → p.2 ∈ (ψf (x j) (hxU j)).target}
  have h𝒪' : IsOpen 𝒪' := by
    refine h𝒪.inter (isOpen_iInter_of_finite fun j => ?_)
    have heq : {p : (Fin 2 → ℝ) × M | p.1 ∈ closure (N j) → p.2 ∈ (ψf (x j) (hxU j)).target} =
        ((closure (N j))ᶜ ×ˢ univ) ∪ (univ ×ˢ (ψf (x j) (hxU j)).target) := by
      ext p
      simp only [mem_ofPred_eq, mem_union, mem_prod, mem_compl_iff, mem_univ, and_true,
        true_and]
      tauto
    rw [heq]
    exact (isClosed_closure.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod (ψf (x j) (hxU j)).open_target)
  have hgraph' : ∀ y ∈ W, (y, h y) ∈ 𝒪' := by
    intro y hy
    refine ⟨hgraph y hy, mem_iInter.2 fun j => ?_⟩
    intro hyN
    exact (hNG' j hyN).2
  have h𝒪ψ : ∀ j, ∀ p ∈ 𝒪', p.1 ∈ closure (N j) → p.2 ∈ (ψf (x j) (hxU j)).target := by
    intro j p hp hp1
    exact (mem_iInter.1 hp.2 j) hp1
  obtain ⟨h', hsm', hlev', hfix, hgr', hemb', havoid⟩ :=
    exists_whitney_cells h6 hf hTc hT hd hW C N (fun j => ψf (x j) (hxU j))
      (fun j => i₀f (x j) (hxU j)) (fun j => hψf (x j) (hxU j)) (fun j => hψfs (x j) (hxU j))
      (fun j => hψff (x j) (hxU j)) hC hN hCN hNc (fun j => (hNU j).trans hUW) hsm hlev hQ hQW
      hemb h𝒪' hgraph' h𝒪ψ
  have hKsub : K ⊆ ⋃ j, C j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hKC hy)
    exact mem_iUnion.2 ⟨j, interior_subset hj⟩
  refine ⟨h', hsm', hlev', ?_, fun y hy => (hgr' y hy).1, ?_, ?_⟩
  · intro y hy
    refine hfix y fun j hyN => hy ?_
    exact hNU j (subset_closure hyN)
  · have hsub : Q ∪ K ⊆ Q ∪ ⋃ j, C j := union_subset_union_right Q hKsub
    exact ⟨fun y hy => hemb'.1 y (hsub hy), hemb'.2.mono hsub⟩
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hKsub hy)
    exact havoid j y hj

theorem exists_levelField_chartDir (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} {m : ℕ}
    {φ : (Fin m → ℝ) → M} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ U)
    (himm : ∀ z ∈ U, Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z)) (hinj : InjOn φ U)
    (hlev : ∀ z ∈ U, f (φ z) = c) (hreg : ∀ z ∈ U, mfderiv I 𝓘(ℝ, ℝ) f (φ z) ≠ 0)
    (hopen : ∀ V ⊆ U, IsOpen V → ∃ G : Set M, IsOpen G ∧ φ '' V = G ∩ f ⁻¹' {c})
    (e : Fin m → ℝ) {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (X : LevelField I f) (V : Set (Fin m → ℝ)), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ z ∈ V, X.Y (φ z) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e := by
  classical
  have hloc : ∀ z₀ ∈ U, ∃ (O : Set M) (Y : (x : M) → TangentSpace I x), IsOpen O ∧ φ z₀ ∈ O ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) O ∧
      (∀ x ∈ O, dfV I f Y x = 0) ∧
      ∀ w ∈ U, φ w ∈ O → Y (φ w) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ w e := by
    intro z₀ hz₀
    obtain ⟨ψ, i₀, r, hr, hball, hψ0, hψs, hψis, hψf⟩ :=
      IndexOnePartner.exists_levelChart hf (x₀ := φ z₀) (hreg z₀ hz₀)
    have hfx₀ : f (φ z₀) = c := hlev z₀ hz₀
    set D : Set (Fin m → ℝ) := U ∩ φ ⁻¹' ψ.target with hDdef
    have hDo : IsOpen D := hφ.continuousOn.isOpen_inter_preimage hU ψ.open_target
    have hz₀D : z₀ ∈ D :=
      ⟨hz₀, by rw [mem_preimage, ← hψ0]; exact ψ.map_source (hball (Metric.mem_ball_self hr))⟩
    have hDU : D ⊆ U := inter_subset_left
    set g : (Fin m → ℝ) → (Fin n → ℝ) := fun w => ψ.symm (φ w) with hgdef
    have hgs : ContDiffOn ℝ ∞ g D :=
      contMDiffOn_iff_contDiffOn.1 (hψis.comp (hφ.mono hDU) (fun w hw => hw.2))
    have hgd : ∀ w ∈ D, HasFDerivAt g (fderiv ℝ g w) w := fun w hw =>
      ((hgs.contDiffAt (hDo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hg0 : ∀ w ∈ D, g w i₀ = 0 := by
      intro w hw
      have h1 := hψf (g w) (ψ.map_target hw.2)
      rw [ψ.right_inv hw.2, hlev w hw.1, hfx₀] at h1
      linarith
    have hgi₀ : ∀ w ∈ D, ∀ a, fderiv ℝ g w a i₀ = 0 := by
      intro w hw a
      have h1 : HasFDerivAt (fun w => g w i₀)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).comp (fderiv ℝ g w)) w :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).hasFDerivAt.comp w (hgd w hw)
      have h2 : HasFDerivAt (fun w => g w i₀) (0 : (Fin m → ℝ) →L[ℝ] ℝ) w :=
        (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hDo.mem_nhds hw) fun w' hw' => hg0 w' hw')
      have := congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L a) (h1.unique h2)
      simpa using this
    have hψd : ∀ y ∈ ψ.source, MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I ψ y := fun y hy =>
      (hψs.contMDiffAt (ψ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hdφ : ∀ w ∈ D, ∀ a, mfderiv 𝓘(ℝ, Fin m → ℝ) I φ w a =
        mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w) (fderiv ℝ g w a) := by
      intro w hw a
      have h1 : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) I (ψ ∘ g) w
          ((mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w)).comp (fderiv ℝ g w)) :=
        (hψd (g w) (ψ.map_target hw.2)).hasMFDerivAt.comp w (hgd w hw).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) I φ w
          ((mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w)).comp (fderiv ℝ g w)) :=
        h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hDo.mem_nhds hw) fun w' hw' =>
          (ψ.right_inv hw'.2).symm)
      rw [h2.mfderiv]
      rfl
    set A : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) := fderiv ℝ g z₀ with hAdef
    have hAinj : Function.Injective A := by
      intro a b hab
      apply himm z₀ hz₀
      rw [hdφ z₀ hz₀D a, hdφ z₀ hz₀D b]
      exact congrArg _ hab
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)))
    have : CompleteSpace ((Fin m → ℝ) × C) := FiniteDimensional.complete ℝ _
    set Gf : (Fin m → ℝ) × C → (Fin n → ℝ) := fun p => g p.1 + (p.2 : Fin n → ℝ) with hGfdef
    set Lp : (Fin m → ℝ) × C → ((Fin m → ℝ) × C →L[ℝ] (Fin n → ℝ)) := fun p =>
      (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ _ _) +
        C.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _) with hLpdef
    have hGd : ∀ p : (Fin m → ℝ) × C, p.1 ∈ D → HasFDerivAt Gf (Lp p) p := by
      intro p hp
      exact ((hgd p.1 hp).comp p (hasFDerivAt_fst)).add
        (C.subtypeL.hasFDerivAt.comp p hasFDerivAt_snd)
    have hD' : IsOpen (Prod.fst ⁻¹' D : Set ((Fin m → ℝ) × C)) := hDo.preimage continuous_fst
    have hGs : ContDiffOn ℝ ∞ Gf (Prod.fst ⁻¹' D) :=
      (hgs.comp contDiff_fst.contDiffOn (fun p hp => hp)).add
        (C.subtypeL.contDiff.comp contDiff_snd).contDiffOn
    have hbij : Function.Bijective (Lp (z₀, 0)) := by
      constructor
      · intro p q hpq
        have h1 : A (p.1 - q.1) = -((p.2 : Fin n → ℝ) - q.2) := by
          simp only [hLpdef, add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            Submodule.subtypeL_apply] at hpq
          rw [map_sub]
          change fderiv ℝ g z₀ p.1 + _ = fderiv ℝ g z₀ q.1 + _ at hpq
          linear_combination hpq
        have h2 : A (p.1 - q.1) ∈ LinearMap.range (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ⊓ C := by
          refine ⟨⟨p.1 - q.1, rfl⟩, ?_⟩
          rw [h1]
          exact C.neg_mem (C.sub_mem p.2.2 q.2.2)
        rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
        have h3 : p.1 = q.1 := sub_eq_zero.1 (hAinj (by rw [h2, map_zero]))
        have h4 : (p.2 : Fin n → ℝ) = q.2 := by
          rw [h2, eq_comm, neg_eq_zero, sub_eq_zero] at h1
          exact h1
        exact Prod.ext h3 (Subtype.ext h4)
      · intro y
        have hy : y ∈ LinearMap.range (A : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ⊔ C := by
          rw [hC.sup_eq_top]; trivial
        obtain ⟨a, ⟨b, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 hy
        exact ⟨(b, ⟨u, hu⟩), rfl⟩
    set Le : ((Fin m → ℝ) × C) ≃L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.ofBijective ((Lp (z₀, 0)) : ((Fin m → ℝ) × C) →ₗ[ℝ] (Fin n → ℝ))
        hbij).toContinuousLinearEquiv with hLedef
    have hLe : (Le : ((Fin m → ℝ) × C) →L[ℝ] (Fin n → ℝ)) = Lp (z₀, 0) := by
      exact ContinuousLinearMap.ext fun p => rfl
    have hz₀D' : ((z₀, (0 : C)) : (Fin m → ℝ) × C) ∈ Prod.fst ⁻¹' D := hz₀D
    have hGc₀ : ContDiffAt ℝ ∞ Gf (z₀, 0) := hGs.contDiffAt (hD'.mem_nhds hz₀D')
    have hGd₀ : HasFDerivAt Gf (Le : ((Fin m → ℝ) × C) →L[ℝ] (Fin n → ℝ)) (z₀, 0) := by
      rw [hLe]; exact hGd _ hz₀D
    set P := hGc₀.toOpenPartialHomeomorph Gf hGd₀ (by simp) with hPdef
    have hPcoe : (P : (Fin m → ℝ) × C → (Fin n → ℝ)) = Gf := rfl
    have hz₀P : ((z₀, (0 : C)) : (Fin m → ℝ) × C) ∈ P.source :=
      hGc₀.mem_toOpenPartialHomeomorph_source hGd₀ (by simp)
    set S : Set ((Fin m → ℝ) × C) := P.source ∩ (Prod.fst ⁻¹' D ∩
      (fun p => fderiv ℝ Gf p) ⁻¹' range
        (ContinuousLinearEquiv.toContinuousLinearMap (R₁ := ℝ) (R₂ := ℝ)
          (M₁ := (Fin m → ℝ) × C) (M₂ := Fin n → ℝ))) with hSdef
    have hSo : IsOpen S := P.open_source.inter
      ((hGs.continuousOn_fderiv_of_isOpen hD' (by simp)).isOpen_inter_preimage hD'
        ContinuousLinearEquiv.isOpen)
    have hz₀S : ((z₀, (0 : C)) : (Fin m → ℝ) × C) ∈ S :=
      ⟨hz₀P, hz₀D', ⟨Le, (hGd₀.fderiv).symm⟩⟩
    set T : Set (Fin n → ℝ) := P '' S with hTdef
    have hTo : IsOpen T := P.isOpen_image_of_subset_source hSo inter_subset_left
    have hPT : ∀ y ∈ T, P.symm y ∈ S ∧ y ∈ P.target := by
      rintro _ ⟨p, hp, rfl⟩
      rw [P.left_inv hp.1]
      exact ⟨hp, P.map_source hp.1⟩
    have hPsymm : ContDiffOn ℝ ∞ P.symm T := by
      intro y hy
      obtain ⟨hyS, hyt⟩ := hPT y hy
      obtain ⟨L, hL⟩ := hyS.2.2
      refine (P.contDiffAt_symm (f₀' := L) hyt ?_ ?_).contDiffWithinAt
      · rw [hL]
        exact (hGs.contDiffAt (hD'.mem_nhds hyS.2.1)).differentiableAt (by simp) |>.hasFDerivAt
      · exact hGs.contDiffAt (hD'.mem_nhds hyS.2.1)
    set N : Set (Fin m → ℝ) := {w | ((w, (0 : C)) : (Fin m → ℝ) × C) ∈ S} with hNdef
    have hNo : IsOpen N := hSo.preimage (continuous_id.prodMk continuous_const)
    have hND : N ⊆ D := fun w hw => hw.2.1
    obtain ⟨Gs, hGso, hGseq⟩ := hopen N (hND.trans hDU) hNo
    set O₁ : Set M := ψ.target ∩ ψ.symm ⁻¹' T with hO₁def
    have hO₁o : IsOpen O₁ := ψ.isOpen_inter_preimage_symm hTo
    set v : M → (Fin n → ℝ) := fun x => fderiv ℝ g (P.symm (ψ.symm x)).1 e with hvdef
    have hfd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w e) D :=
      (hgs.fderiv_of_isOpen hDo (by simp)).clm_apply contDiffOn_const
    have hvT : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g (P.symm y).1 e) T :=
      hfd.comp (contDiff_fst.comp_contDiffOn hPsymm) (fun y hy => (hPT y hy).1.2.1)
    have hv : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ v O₁ :=
      (contMDiffOn_iff_contDiffOn.2 hvT).comp (hψis.mono inter_subset_left) (fun x hx => hx.2)
    have hPw : ∀ w ∈ N, P.symm (g w) = (w, 0) := by
      intro w hw
      have h1 : P (w, 0) = g w := by
        rw [hPcoe]; simp [hGfdef]
      rw [← h1, P.left_inv hw.1]
    refine ⟨O₁ ∩ Gs, fun x => (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (ψ.symm x) (v x) : TangentSpace I x),
      hO₁o.inter hGso, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨hz₀D.2, ?_⟩, ?_⟩
      · refine ⟨(z₀, 0), hz₀S, ?_⟩
        rw [hPcoe]; simp [hGfdef, hgdef]
      · have h1 : φ z₀ ∈ φ '' N := ⟨z₀, hz₀S, rfl⟩
        rw [hGseq] at h1
        exact h1.1
    · have h1 := hψs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) ψ.open_source.uniqueMDiffOn
      have h2 : ContMDiffOn I (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x =>
          (⟨ψ.symm x, v x⟩ : TangentBundle 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ))) O₁ := by
        intro x hx
        rw [Bundle.contMDiffWithinAt_totalSpace]
        refine ⟨(hψis.mono inter_subset_left) x hx, ?_⟩
        simp only [mfld_simps]
        exact hv x hx
      refine ((h1.comp h2 ?_).congr ?_).mono inter_subset_left
      · intro x hx
        exact ψ.map_target hx.1
      · intro x hx
        have hs : ψ.symm x ∈ ψ.source := ψ.map_target hx.1
        simp only [Function.comp, tangentMapWithin, mfderivWithin_of_isOpen ψ.open_source hs]
        exact Bundle.TotalSpace.ext (ψ.right_inv hx.1).symm HEq.rfl
    · intro x hx
      set y := ψ.symm x with hydef
      have hy : y ∈ ψ.source := ψ.map_target hx.1.1
      have hxy : ψ y = x := ψ.right_inv hx.1.1
      have hwD : (P.symm y).1 ∈ D := (hPT _ hx.1.2).1.2.1
      have hcomp : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f ∘ ψ) y
          ((mfderiv I 𝓘(ℝ, ℝ) f (ψ y)).comp (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ y)) :=
        (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp y (hψd y hy).hasMFDerivAt
      have hlin : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) (f ∘ ψ) y
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀) := by
        have h1 : HasFDerivAt (fun y : Fin n → ℝ => f (φ z₀) + y i₀)
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀) y :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).hasFDerivAt.const_add _
        exact h1.hasMFDerivAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (ψ.open_source.mem_nhds hy) fun y' hy' => hψf y' hy')
      have heq := hcomp.mfderiv.symm.trans hlin.mfderiv
      have h2 : mfderiv I 𝓘(ℝ, ℝ) f (ψ y) (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ y (v x)) = 0 :=
        (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (v x)) heq).trans (hgi₀ _ hwD e)
      unfold dfV
      change NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, ℝ) f x
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ y (v x))) = 0
      rw [← hxy] at h2 ⊢
      rw [h2]
      simp
    · intro w hw hwO
      have h1 : φ w ∈ φ '' N := by
        rw [hGseq]; exact ⟨hwO.2, hlev w hw⟩
      obtain ⟨w', hw'N, hw'⟩ := h1
      have hww' : w' = w := hinj (hDU (hND hw'N)) hw hw'
      subst hww'
      have hPw' := hPw w' hw'N
      change mfderiv 𝓘(ℝ, Fin n → ℝ) I ψ (g w') (fderiv ℝ g (P.symm (g w')).1 e) = _
      rw [hPw', hdφ w' (hND hw'N) e]
  have hloc' : ∀ z : Fin m → ℝ, ∃ (O : Set M) (Y : (x : M) → TangentSpace I x), IsOpen O ∧
      (z ∈ U → φ z ∈ O) ∧
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, Y x⟩ : TangentBundle I M)) O ∧
      (∀ x ∈ O, dfV I f Y x = 0) ∧
      ∀ w ∈ U, φ w ∈ O → Y (φ w) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ w e := by
    intro z
    by_cases hz : z ∈ U
    · obtain ⟨O, Y, h1, h2, h3, h4, h5⟩ := hloc z hz
      exact ⟨O, Y, h1, fun _ => h2, h3, h4, h5⟩
    · exact ⟨∅, fun _ => 0, isOpen_empty, fun h => absurd h hz, contMDiffOn_empty,
        fun x hx => absurd hx (notMem_empty x), fun w _ hw => absurd hw (notMem_empty _)⟩
  choose O Y hO hzO hYs hYl hYe using hloc'
  have hKc : IsCompact (φ '' K) := hK.image_of_continuousOn (hφ.continuousOn.mono hKU)
  obtain ⟨t, χ, hχs, -, hχc, hχO, -, -, hχ1⟩ := exists_finite_smoothPartition (I := I) hKc hO
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_iUnion.2 ⟨z, hzO z (hKU hz)⟩)
  have hZ : ∀ z, ∃ Z : LevelField I f, ∀ x, Z.Y x = χ z x • Y z x := fun z =>
    LevelField.exists_smul_of_contMDiffOn (hO z) (hYs z) (hYl z) (hχs z) (hχc z) (hχO z)
  choose Z hZ using hZ
  obtain ⟨X, hX⟩ := LevelField.exists_sum_smul t (χ := fun _ _ => (1 : ℝ))
    (fun _ _ => contMDiff_const) Z
  obtain ⟨S, hSo, hKS, hS1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨X, U ∩ φ ⁻¹' S, hφ.continuousOn.isOpen_inter_preimage hU hSo,
    fun z hz => ⟨hKU hz, hKS ⟨z, hz, rfl⟩⟩, inter_subset_left, ?_⟩
  rintro z ⟨hzU, hzS⟩
  rw [hX]
  have hterm : ∀ i ∈ t, (1 : ℝ) • (Z i).Y (φ z) =
      χ i (φ z) • (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e : TangentSpace I (φ z)) := by
    intro i _
    rw [one_smul, hZ]
    by_cases h : φ z ∈ tsupport (χ i)
    · rw [hYe i z hzU (hχO i h)]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hS1 hzS, one_smul]

theorem LevelField.flow_eq_of_chartDir (X : LevelField I f) {m : ℕ} {φ : (Fin m → ℝ) → M}
    {V : Set (Fin m → ℝ)} (hV : IsOpen V) (hφ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ V)
    {e : Fin m → ℝ} (hX : ∀ z ∈ V, X.Y (φ z) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e)
    {z : Fin m → ℝ} {s : ℝ} (hseg : ∀ τ ∈ uIcc 0 s, z + τ • e ∈ V) :
    X.flow s (φ z) = φ (z + s • e) := by
  classical
  have hAo : IsOpen {τ : ℝ | z + τ • e ∈ V} :=
    hV.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := s)).exists_thickening_subset_open
    hAo (fun τ hτ => hseg τ hτ)
  have hab : min 0 s ≤ max 0 s := min_le_max
  have hIoo : Ioo (min 0 s - δ) (max 0 s + δ) ⊆ {τ : ℝ | z + τ • e ∈ V} := by
    intro τ hτ
    apply hδA
    rw [Metric.mem_thickening_iff]
    refine ⟨max (min 0 s) (min τ (max 0 s)), ?_, ?_⟩
    · rw [uIcc]
      exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    · rw [Real.dist_eq, abs_sub_lt_iff]
      obtain ⟨h1, h2⟩ := hτ
      constructor <;> rcases max_cases (min 0 s) (min τ (max 0 s)) with h | h <;>
        rcases min_cases τ (max 0 s) with h' | h' <;> linarith [h.1, h'.1]
  have hγ : IsMIntegralCurveOn (fun τ : ℝ => φ (z + τ • e)) X.Y (Ioo (min 0 s - δ) (max 0 s + δ)) := by
    intro τ hτ
    have hw : z + τ • e ∈ V := hIoo hτ
    have hφd : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e)
        (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e)) :=
      ((hφ.contMDiffAt (hV.mem_nhds hw)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin m → ℝ) (fun τ : ℝ => z + τ • e) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight e) := by
      have h0 : HasFDerivAt (fun τ : ℝ => z + τ • e) ((1 : ℝ →L[ℝ] ℝ).smulRight e) τ := by
        have h1 := (((hasDerivAt_id τ).smul_const e).const_add z).hasFDerivAt
        simp only [id, one_smul] at h1
        exact h1
      exact hasMFDerivAt_iff_hasFDerivAt.mpr h0
    have hc := hφd.comp τ hlin
    have heq : (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight e) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (X.Y (φ (z + τ • e))) := by
      rw [hX _ hw]
      ext
      simp only [ContinuousLinearMap.comp_apply]
      refine (congrArg (mfderiv 𝓘(ℝ, Fin m → ℝ) I φ (z + τ • e))
        (show ((1 : ℝ →L[ℝ] ℝ).smulRight e) 1 = e by simp)).trans ?_
      simp
    exact (hc.congr_mfderiv heq).hasMFDerivWithinAt
  have hflow : IsMIntegralCurveOn (fun τ : ℝ => X.flow τ (φ z)) X.Y
      (Ioo (min 0 s - δ) (max 0 s + δ)) :=
    (DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X.Y _ (φ z)).isMIntegralCurveOn _
  have h0 : (0 : ℝ) ∈ Ioo (min 0 s - δ) (max 0 s + δ) :=
    ⟨by linarith [min_le_left (0 : ℝ) s], by linarith [le_max_left (0 : ℝ) s]⟩
  have hs : s ∈ Ioo (min 0 s - δ) (max 0 s + δ) :=
    ⟨by linarith [min_le_right (0 : ℝ) s], by linarith [le_max_right (0 : ℝ) s]⟩
  have hv1 : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) 1 (fun x => (⟨x, X.Y x⟩ : TangentBundle I M)) :=
    X.smooth.of_le (by norm_num)
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hv1 hflow hγ
    (by
      simp only [zero_smul, add_zero]
      exact DifferentialGeometry.Analysis.ODE.curveAt_zero X.Y _ (φ z))
  exact hEq hs

theorem LevelField.comp_flow (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (X : LevelField I f) (t : ℝ)
    (x : M) : f (X.flow t x) = f x := by
  obtain ⟨-, hlev, -⟩ := flowChart_spec (d := 0) (r := 1) (m := 1) hf rfl ![X]
    (fun _ => x) (Ω := Set.univ) isOpen_univ contMDiffOn_const
  have h := hlev ![t]
  have heq : flowChart 0 1 ![X] (fun _ => x) (m := 1) ![t] = X.flow t x := by
    simp [flowChart, coordN, List.finRange_succ]
  rw [heq] at h
  exact h

theorem LevelField.eventually_flow_eq_of_chartDir (X : LevelField I f) {m : ℕ}
    {φ : (Fin m → ℝ) → M} {V : Set (Fin m → ℝ)} (hV : IsOpen V)
    (hφ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) I ∞ φ V) {e : Fin m → ℝ}
    (hX : ∀ z ∈ V, X.Y (φ z) = mfderiv 𝓘(ℝ, Fin m → ℝ) I φ z e) {z₀ : Fin m → ℝ} (hz₀ : z₀ ∈ V) :
    ∀ᶠ p : (Fin m → ℝ) × ℝ in 𝓝 (z₀, 0),
      p.1 + p.2 • e ∈ V ∧ X.flow p.2 (φ p.1) = φ (p.1 + p.2 • e) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV z₀ hz₀
  have hc : (0 : ℝ) < r / 2 / (‖e‖ + 1) := by positivity
  have h1 : ∀ᶠ p : (Fin m → ℝ) × ℝ in 𝓝 (z₀, 0), dist p.1 z₀ < r / 2 :=
    (continuous_fst.tendsto (z₀, (0 : ℝ))) (Metric.ball_mem_nhds z₀ (by positivity))
  have h2 : ∀ᶠ p : (Fin m → ℝ) × ℝ in 𝓝 (z₀, 0), dist p.2 0 < r / 2 / (‖e‖ + 1) :=
    (continuous_snd.tendsto (z₀, (0 : ℝ))) (Metric.ball_mem_nhds (0 : ℝ) hc)
  filter_upwards [h1, h2] with p hp1 hp2
  have hseg : ∀ τ ∈ uIcc 0 p.2, p.1 + τ • e ∈ V := by
    intro τ hτ
    apply hball
    rw [Metric.mem_ball]
    have hτ' : |τ| ≤ |p.2| := by
      rcases le_total 0 p.2 with h | h
      · rw [uIcc_of_le h] at hτ
        rw [abs_of_nonneg hτ.1, abs_of_nonneg h]; exact hτ.2
      · rw [uIcc_of_ge h] at hτ
        rw [abs_of_nonpos hτ.2, abs_of_nonpos h]; linarith [hτ.1]
    have hp2' : |p.2| < r / 2 / (‖e‖ + 1) := by
      simpa [Real.dist_eq] using hp2
    have hne : ‖τ • e‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have he : 0 ≤ ‖e‖ := norm_nonneg e
      have hlt : |p.2| * (‖e‖ + 1) < r / 2 := by
        rwa [lt_div_iff₀ (by positivity)] at hp2'
      nlinarith [abs_nonneg τ, abs_nonneg p.2]
    calc dist (p.1 + τ • e) z₀ ≤ dist p.1 z₀ + ‖τ • e‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖p.1 + τ • e - z₀‖ = ‖(p.1 - z₀) + τ • e‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add hp1 hne
      _ = r := by ring
  refine ⟨hseg p.2 right_mem_uIcc, ?_⟩
  exact X.flow_eq_of_chartDir hV hφ hX hseg

theorem LevelField.exists_flow_mem (X : LevelField I f) {γ : ℝ → M} (hγ : Continuous γ)
    {J : Set ℝ} (hJ : IsCompact J) {O : Set M} (hO : IsOpen O) (hJO : ∀ t ∈ J, γ t ∈ O) :
    ∃ η > 0, ∀ t t' : ℝ, t' ∈ J → |t - t'| < η → ∀ s : ℝ, |s| < η → X.flow s (γ t) ∈ O := by
  have hF : Continuous (fun p : ℝ × ℝ => X.flow p.2 (γ p.1)) := by
    have hΦ := (DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport
      X.Y X.smooth X.compact).continuous
    exact hΦ.comp (continuous_snd.prodMk (hγ.comp continuous_fst))
  have hP : IsOpen ((fun p : ℝ × ℝ => X.flow p.2 (γ p.1)) ⁻¹' O) := hO.preimage hF
  have hK : IsCompact (J ×ˢ ({0} : Set ℝ)) := hJ.prod isCompact_singleton
  have hKP : J ×ˢ ({0} : Set ℝ) ⊆ (fun p : ℝ × ℝ => X.flow p.2 (γ p.1)) ⁻¹' O := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    simp only [Set.mem_singleton_iff] at hs
    subst hs
    have h0 : X.flow 0 (γ t) = γ t :=
      DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ (γ t)
    simp only [Set.mem_preimage, h0]
    exact hJO t ht
  obtain ⟨δ, hδ, hδP⟩ := hK.exists_thickening_subset_open hP hKP
  refine ⟨δ, hδ, fun t t' ht' htt' s hs => ?_⟩
  have hmem : (t, s) ∈ Metric.thickening δ (J ×ˢ ({0} : Set ℝ)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(t', 0), ⟨ht', rfl⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt htt' hs
  exact hδP hmem

theorem exists_flowStrip (X : LevelField I f) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinj : InjOn γ (Icc t₀ t₁))
    (hind : ∀ t ∈ Icc t₀ t₁,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)), X.Y (γ t)]) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0))) ∧
      (∀ (t : ℝ) (v : Fin 2 → ℝ),
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0))) ![t, 0] v =
          v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) + v 1 • X.Y (γ t)) ∧
      ∃ η > 0, isInjImmersionOn I (fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)))
        {p | p 0 ∈ Ioo (t₀ - η) (t₁ + η) ∧ p 1 ∈ Ioo (-η) η} := by
  classical
  set F : (Fin 2 → ℝ) → M := fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)) with hFdef
  let Φ : ℝ × M → M := fun q => X.flow q.1 q.2
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_compactSupport X.Y
      X.smooth X.compact
  have hΦ0 : ∀ x, X.flow 0 x = x := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hΦcurve : ∀ x, IsMIntegralCurve (fun t => X.flow t x) X.Y := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_integralCurve _ _ x
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1
  have hπ₀ : ∀ p, π₀ p = p 0 := fun p => rfl
  have hπ₁ : ∀ p, π₁ p = p 1 := fun p => rfl
  have hγ₀ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun p : Fin 2 → ℝ => γ (p 0)) :=
    hγ.comp π₀.contMDiff
  have hpairS : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : Fin 2 → ℝ => (π₁ p, γ (p 0))) :=
    π₁.contMDiff.prodMk hγ₀
  have hFeq : F = Φ ∘ fun p : Fin 2 → ℝ => (π₁ p, γ (p 0)) := rfl
  have hFs : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) I ∞ F := by
    rw [hFeq]; exact hΦ.comp hpairS
  have hderiv : ∀ (t : ℝ) (v : Fin 2 → ℝ),
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F ![t, 0] v =
        v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) + v 1 • X.Y (γ t) := by
    intro t v
    have hpt : (fun p : Fin 2 → ℝ => (π₁ p, γ (p 0))) ![t, 0] = ((0 : ℝ), γ t) := by simp [hπ₁]
    have hpair : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, ℝ).prod I)
        (fun p : Fin 2 → ℝ => (π₁ p, γ (p 0))) ![t, 0] :=
      hpairS.mdifferentiableAt (by simp)
    have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Φ ((0 : ℝ), γ t) :=
      hΦ.mdifferentiable (by simp) _
    rw [hFeq]
    refine (mfderiv_comp_apply_of_eq ![t, 0] hΦd hpair hpt v).trans ?_
    rw [MDifferentiableAt.mfderiv_prod ((π₁.contMDiff (n := 1)).mdifferentiable one_ne_zero _)
      (hγ₀.mdifferentiableAt (by simp))]
    refine (mfderiv_prod_eq_add_apply hΦd).trans ?_
    have h1 : ∀ a : ℝ, (mfderiv 𝓘(ℝ, ℝ) I (fun z => Φ (z, γ t)) 0 a : Fin n → ℝ) =
        a • X.Y (γ t) := by
      intro a
      have := (hΦcurve (γ t) 0).mfderiv
      simp only [Φ]
      rw [this]
      change (1 : ℝ →L[ℝ] ℝ) a • X.Y (X.flow 0 (γ t)) = a • X.Y (γ t)
      rw [hΦ0]
      rfl
    have h2 : (fun z => Φ (0, z)) = id := funext fun z => hΦ0 z
    have h3 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) π₁ ![t, 0] = π₁ := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      apply ContinuousLinearMap.ext
      intro w
      rfl
    have h4 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => γ (p 0)) ![t, 0] v =
        v 0 • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)) := by
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ.mdifferentiableAt (by simp)
      have hπd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) π₀ ![t, 0] :=
        (π₀.contMDiff (n := 1)).mdifferentiable one_ne_zero _
      have hq : π₀ ![t, 0] = t := by simp [hπ₀]
      have e1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
        ![t, 0] (hq ▸ hγd) hπd hq v
      have e2 : mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) π₀ ![t, 0] = π₀ := by
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
        apply ContinuousLinearMap.ext
        intro w
        rfl
      change mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (γ ∘ π₀) ![t, 0] v = _
      rw [e1, e2]
      have h5 : ∀ a : ℝ, (mfderiv 𝓘(ℝ, ℝ) I γ t a : Fin n → ℝ) =
          a • (mfderiv 𝓘(ℝ, ℝ) I γ t 1 : Fin n → ℝ) := fun a => by
        rw [← map_smul]
        exact congrArg (fun w : ℝ => (mfderiv 𝓘(ℝ, ℝ) I γ t w : Fin n → ℝ))
          (by simp : a = a • (1 : ℝ))
      rw [hπ₀]
      exact h5 (v 0)
    dsimp only
    rw [h2, mfderiv_id, h3]
    change (show Fin n → ℝ from mfderiv 𝓘(ℝ, ℝ) I (fun z => Φ (z, γ t)) 0 (π₁ v)) +
      (show Fin n → ℝ from
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun p : Fin 2 → ℝ => γ (p 0)) ![t, 0] v) = _
    rw [h1, h4, hπ₁, add_comm]
    rfl
  refine ⟨hFs, hderiv, ?_⟩
  let ι : ℝ → (Fin 2 → ℝ) := fun s => ![s, 0]
  have hι : Continuous ι := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  set K : Set (Fin 2 → ℝ) := ι '' Icc t₀ t₁ with hKdef
  have hK : IsCompact K := isCompact_Icc.image hι
  have hFι : ∀ s, F (ι s) = γ s := fun s => by
    simp only [hFdef, ι, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hΦ0 (γ s)
  have himmK : ∀ y ∈ K, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F y) := by
    rintro _ ⟨s, hs, rfl⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' := hv
    simp only [ι] at hv'
    rw [hderiv s v] at hv'
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 (hind s hs) (v 0) (v 1) hv'
    funext i
    fin_cases i
    · exact h0
    · exact h1
  have hinjK : InjOn F K := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ hss'
    rw [hFι, hFι] at hss'
    rw [hinj hs hs' hss']
  obtain ⟨U, hUo, hKU, -, hinjU, himmU⟩ := exists_injOn_nhds_of_immersion (I := I) isOpen_univ
    ((hFs.of_le (by norm_num)).contMDiffOn) hK (subset_univ _) himmK hinjK
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hUo hKU
  have hbox : {p : Fin 2 → ℝ | p 0 ∈ Ioo (t₀ - δ) (t₁ + δ) ∧ p 1 ∈ Ioo (-δ) δ} ⊆ U := by
    rintro p ⟨⟨hp0, hp0'⟩, ⟨hp1, hp1'⟩⟩
    refine hδU (Metric.mem_thickening_iff.2 ⟨ι (max t₀ (min t₁ (p 0))), ⟨_, ⟨le_max_left _ _,
      max_le ht (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    refine (dist_pi_lt_iff hδ).2 fun i => ?_
    fin_cases i
    · simp only [ι, Real.dist_eq]
      change |p 0 - max t₀ (min t₁ (p 0))| < δ
      rw [abs_sub_lt_iff]
      rcases le_total (p 0) t₁ with h | h
      · rw [min_eq_right h]
        rcases le_total t₀ (p 0) with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith
      · rw [min_eq_left h, max_eq_right ht]; constructor <;> linarith
    · simp only [ι, Real.dist_eq]
      change |p 1 - 0| < δ
      rw [sub_zero, abs_lt]
      exact ⟨hp1, hp1'⟩
  exact ⟨δ, hδ, fun y hy => himmU y (hbox hy), hinjU.mono hbox⟩

theorem exists_flowStrip_zero_iff (X : LevelField I f) {γ : ℝ → M} (hγ : Continuous γ)
    {t₀ t₁ : ℝ} {s : ℕ} {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hG0 : ∀ t ∈ Icc t₀ t₁, G (γ t) = 0)
    (htr : ∀ t ∈ Icc t₀ t₁,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X.Y (γ t)) ≠ 0) :
    ∃ η > 0, ∀ t ∈ Icc t₀ t₁, ∀ s' ∈ Ioo (-η) η,
      X.flow s' (γ t) ∈ O ∧ (G (X.flow s' (γ t)) = 0 ↔ s' = 0) := by
  classical
  have hΦc : Continuous (fun p : ℝ × M => X.flow p.1 p.2) :=
    DifferentialGeometry.Analysis.ODE.continuous_globalFlow_of_compactSupport X.Y X.smooth
      X.compact
  have hΦ0 : ∀ x, X.flow 0 x = x := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hcurve : ∀ x, IsMIntegralCurve (fun t => X.flow t x) X.Y := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_integralCurve _ _ x
  let F : ℝ × ℝ → M := fun q => X.flow q.2 (γ q.1)
  have hFc : Continuous F :=
    hΦc.comp (continuous_snd.prodMk (hγ.comp continuous_fst))
  let dG : M → EuclideanSpace ℝ (Fin s) := fun x =>
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G x (X.Y x) : EuclideanSpace ℝ (Fin s))
  have hdG : ContinuousOn dG O :=
    continuousOn_mfderiv_apply hO (hG.of_le (by simp)) X.smooth.continuous.continuousOn
  let W : Set (ℝ × ℝ) := F ⁻¹' O ∩ (fun q : ℝ × ℝ => γ q.1) ⁻¹' O
  have hW : IsOpen W :=
    (hO.preimage hFc).inter (hO.preimage (hγ.comp continuous_fst))
  let Ψ : ℝ × ℝ → ℝ := fun q => inner ℝ (dG (γ q.1)) (dG (F q))
  have hΨ : ContinuousOn Ψ W := by
    refine ContinuousOn.inner ?_ ?_
    · exact hdG.comp (hγ.comp continuous_fst).continuousOn fun q hq => hq.2
    · exact hdG.comp hFc.continuousOn fun q hq => hq.1
  let P : Set (ℝ × ℝ) := W ∩ Ψ ⁻¹' Ioi 0
  have hP : IsOpen P := hΨ.isOpen_inter_preimage hW isOpen_Ioi
  have hsub : Icc t₀ t₁ ×ˢ ({0} : Set ℝ) ⊆ P := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    simp only [mem_singleton_iff] at hz
    subst hz
    have hF : F (t, 0) = γ t := hΦ0 (γ t)
    refine ⟨⟨?_, hγO t ht⟩, ?_⟩
    · change F (t, 0) ∈ O
      rw [hF]; exact hγO t ht
    · change 0 < inner ℝ (dG (γ t)) (dG (F (t, 0)))
      rw [hF, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.2 (htr t ht)) 2
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hP hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hgood : ∀ t ∈ Icc t₀ t₁, ∀ s' ∈ Ioo (-η) η, (t, s') ∈ P := by
    intro t ht s' hs'
    refine huv ⟨hu ht, hball ?_⟩
    rw [Real.ball_eq_Ioo]
    simpa using hs'
  refine ⟨η, hη, fun t ht s' hs' => ⟨(hgood t ht s' hs').1.1, ?_⟩⟩
  let h : ℝ → ℝ := fun σ => inner ℝ (dG (γ t)) (G (X.flow σ (γ t)))
  have hderiv : ∀ σ ∈ Ioo (-η) η, HasDerivAt h (Ψ (t, σ)) σ := by
    intro σ hσ
    have hmem : X.flow σ (γ t) ∈ O := (hgood t ht σ hσ).1.1
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (X.flow σ (γ t)) :=
      ((hG.contMDiffAt (hO.mem_nhds hmem)).mdifferentiableAt (by simp))
    have hc := (hGd.hasMFDerivAt).comp σ (hcurve (γ t) σ)
    have hfd := hasMFDerivAt_iff_hasFDerivAt.1 hc
    have hf : HasDerivAt (G ∘ fun σ' => X.flow σ' (γ t)) (dG (X.flow σ (γ t))) σ := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hfd.congr_fderiv ?_)
      refine ContinuousLinearMap.ext fun a => ?_
      change (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (X.flow σ (γ t)))
          ((show ℝ from a) • (X.Y (X.flow σ (γ t)) : Fin n → ℝ)) =
            (show ℝ from a) • dG (X.flow σ (γ t))
      rw [ContinuousLinearMap.map_smul]
      rfl
    have hi := (hasDerivAt_const σ (dG (γ t))).inner ℝ hf
    have hΨeq : Ψ (t, σ) = inner ℝ (dG (γ t)) (dG (X.flow σ (γ t))) +
        inner ℝ (0 : EuclideanSpace ℝ (Fin s)) ((G ∘ fun σ' => X.flow σ' (γ t)) σ) := by
      rw [inner_zero_left, add_zero]
    rw [hΨeq]
    exact hi
  have hmono : StrictMonoOn h (Ioo (-η) η) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact fun σ hσ => (hderiv σ hσ).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Ioo] at hσ
      rw [(hderiv σ hσ).deriv]
      exact (hgood t ht σ hσ).2
  have h0 : h 0 = 0 := by
    simp only [h, hΦ0, hG0 t ht, inner_zero_right]
  have h0mem : (0 : ℝ) ∈ Ioo (-η) η := ⟨by linarith, hη⟩
  constructor
  · intro hz
    have : h s' = h 0 := by
      rw [h0]; simp only [h, hz, inner_zero_right]
    exact hmono.injOn hs' h0mem this
  · rintro rfl
    rw [hΦ0]; exact hG0 t ht

theorem exists_reparamFlowStrip (X : LevelField I f) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hinj : InjOn γ (Icc t₀ t₁))
    (hind : ∀ t ∈ Icc t₀ t₁,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γ t 1 : TangentSpace I (γ t)), X.Y (γ t)])
    {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {σ τ : (Fin 2 → ℝ) → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ Ω) (hτ : ContDiffOn ℝ ∞ τ Ω)
    (hστ : InjOn (fun y => ![σ y, τ y]) Ω)
    (hστd : ∀ y ∈ Ω, Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ => ![σ y', τ y']) y)) :
    ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => X.flow (τ y) (γ (σ y))) Ω ∧
      (∀ y ∈ Ω, τ y = 0 → ∀ v : Fin 2 → ℝ,
        mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γ (σ y'))) y v =
          fderiv ℝ σ y v • (mfderiv 𝓘(ℝ, ℝ) I γ (σ y) 1 : TangentSpace I (γ (σ y))) +
            fderiv ℝ τ y v • X.Y (γ (σ y))) ∧
      ∃ η > 0, isInjImmersionOn I (fun y => X.flow (τ y) (γ (σ y)))
        (Ω ∩ {y | σ y ∈ Ioo (t₀ - η) (t₁ + η) ∧ τ y ∈ Ioo (-η) η}) := by
  obtain ⟨hFs, hdF, η, hη, hFimm, hFinj⟩ := exists_flowStrip X hγ ht hinj hind
  set F : (Fin 2 → ℝ) → M := fun p : Fin 2 → ℝ => X.flow (p 1) (γ (p 0)) with hFdef
  set g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => ![σ y, τ y] with hgdef
  have hfun : (fun y' => X.flow (τ y') (γ (σ y'))) = F ∘ g := by
    funext y'
    simp [hFdef, hgdef]
  have hg : ContDiffOn ℝ ∞ g Ω := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · simpa [hgdef] using hσ
    · simpa [hgdef] using hτ
  have hgd : ∀ y ∈ Ω, DifferentiableAt ℝ g y := fun y hy =>
    (hg.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hσd : ∀ y ∈ Ω, DifferentiableAt ℝ σ y := fun y hy =>
    (hσ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hτd : ∀ y ∈ Ω, DifferentiableAt ℝ τ y := fun y hy =>
    (hτ.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hy)
  have hmg : ∀ y ∈ Ω, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) g y = fderiv ℝ g y := fun y _ =>
    mfderiv_eq_fderiv
  have hcomp : ∀ y ∈ Ω, mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (F ∘ g) y =
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (g y)).comp (fderiv ℝ g y) := by
    intro y hy
    rw [mfderiv_comp y ((hFs (g y)).mdifferentiableAt (by simp))
      (hgd y hy).mdifferentiableAt, hmg y hy]
    rfl
  refine ⟨?_, ?_, η, hη, ?_, ?_⟩
  · rw [hfun]
    exact hFs.comp_contMDiffOn hg.contMDiffOn
  · intro y hy hτ0 v
    rw [hfun, hcomp y hy]
    have hgy : g y = ![σ y, 0] := by simp [hgdef, hτ0]
    have hgv0 : fderiv ℝ g y v 0 = fderiv ℝ σ y v := by
      have h := (hasFDerivAt_pi'.1 (hgd y hy).hasFDerivAt) 0
      have he : (fun x => g x 0) = σ := by
        funext x
        simp [hgdef]
      rw [he] at h
      rw [h.fderiv]
      rfl
    have hgv1 : fderiv ℝ g y v 1 = fderiv ℝ τ y v := by
      have h := (hasFDerivAt_pi'.1 (hgd y hy).hasFDerivAt) 1
      have he : (fun x => g x 1) = τ := by
        funext x
        simp [hgdef]
      rw [he] at h
      rw [h.fderiv]
      rfl
    change mfderiv 𝓘(ℝ, Fin 2 → ℝ) I F (g y) (fderiv ℝ g y v) = _
    rw [hgy, hdF, hgv0, hgv1]
  · intro y hy
    rw [hfun, hcomp y hy.1]
    have hmem : g y ∈ {p : Fin 2 → ℝ | p 0 ∈ Ioo (t₀ - η) (t₁ + η) ∧ p 1 ∈ Ioo (-η) η} := by
      refine ⟨?_, ?_⟩
      · simpa [hgdef] using hy.2.1
      · simpa [hgdef] using hy.2.2
    exact (hFimm (g y) hmem).comp (hστd y hy.1)
  · rw [hfun]
    refine hFinj.comp (hστ.mono inter_subset_left) ?_
    intro y hy
    refine ⟨?_, ?_⟩
    · simpa [hgdef] using hy.2.1
    · simpa [hgdef] using hy.2.2

theorem exists_levelField_at (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ}
    {G : M → EuclideanSpace ℝ (Fin s)} {O S : Set M} (hO : IsOpen O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hsub : ∀ z ∈ S, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I z,
      mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z v = w)
    {z₀ : M} (hz₀ : mfderiv I 𝓘(ℝ, ℝ) f z₀ ≠ 0) (v₀ : TangentSpace I z₀)
    (hv₀ : mfderiv I 𝓘(ℝ, ℝ) f z₀ v₀ = 0)
    (hv₀G : z₀ ∈ S → mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z₀ v₀ = 0) :
    ∃ Z : LevelField I f, Z.Y z₀ = v₀ ∧ ∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Z.Y z') = 0 := by
  classical
  have gen : ∀ (s' : ℕ) (G' : M → EuclideanSpace ℝ (Fin s')) (N₀ : Set M), N₀ ∈ 𝓝 z₀ →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) ∞ G' N₀ →
      (∀ w : EuclideanSpace ℝ (Fin s'), ∃ v : TangentSpace I z₀,
        mfderiv I 𝓘(ℝ, ℝ) f z₀ v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z₀ v = w) →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z₀ v₀ = 0 →
      ∃ (k : ℕ) (Ys : Fin k → LevelField I f) (N : Set M), N ∈ 𝓝 z₀ ∧
        (∀ z ∈ N, ∀ j, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z ((Ys j).Y z) = 0) ∧
        ∃ c : Fin k → ℝ, ∑ j, c j • (Ys j).Y z₀ = v₀ := by
    intro s' G' N₀ hN₀ hG' hsub' hv'
    let A : (Fin n → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f z₀
    let B : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin s') :=
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z₀
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin s') :=
      LinearMap.prod A.toLinearMap B.toLinearMap
    have hL : ∀ v, L v = (A v, B v) := fun v => rfl
    obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, A u = 1 := by
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin n → ℝ, A u₀ ≠ 0 := by
        by_contra hC
        exact hz₀ (ContinuousLinearMap.ext fun u₀ => by
          by_contra h
          exact hC ⟨u₀, h⟩)
      refine ⟨(A u₀)⁻¹ • u₀, ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
    have hsurj : Function.Surjective L := by
      rintro ⟨a, w⟩
      obtain ⟨v', hv1, hv2⟩ := hsub' (w - a • B u)
      let v : Fin n → ℝ := v'
      refine ⟨a • u + v, ?_⟩
      rw [hL]
      have e1 : A (a • u + v) = a := by
        rw [map_add, map_smul, hu]
        rw [show A v = 0 from hv1]; simp
      have e2 : B (a • u + v) = w := by
        rw [map_add, map_smul]
        rw [show B v = w - a • B u from hv2]; abel
      rw [e1, e2]
    have hrank := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self, Module.finrank_fin_fun] at hrank
    obtain ⟨Ys, N, hN, htan, hind⟩ := exists_adaptedFields hf
      (k := Module.finrank ℝ L.ker) (s := s') (by omega) G' z₀ ⟨N₀, hN₀, hG'⟩ hz₀ hsub'
    refine ⟨Module.finrank ℝ L.ker, Ys, N, hN, htan, ?_⟩
    let Yv : Fin (Module.finrank ℝ L.ker) → (Fin n → ℝ) := fun j => (Ys j).Y z₀
    have hind' : LinearIndependent ℝ Yv := hind
    have hmem : ∀ j, Yv j ∈ LinearMap.ker L := by
      intro j
      refine LinearMap.mem_ker.2 ?_
      rw [hL (Yv j)]
      have h1 : A (Yv j) = 0 := (Ys j).level z₀
      have h2 : B (Yv j) = 0 := htan z₀ (mem_of_mem_nhds hN) j
      rw [h1, h2]; rfl
    have hspan : Submodule.span ℝ (Set.range Yv) = LinearMap.ker L := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (Set.range_subset_iff.2 hmem)) ?_
      rw [finrank_span_eq_card hind', Fintype.card_fin]
    let w₀ : Fin n → ℝ := v₀
    have hv₀L : w₀ ∈ LinearMap.ker L := by
      refine LinearMap.mem_ker.2 ?_
      rw [hL w₀]
      have h1 : A w₀ = 0 := hv₀
      have h2 : B w₀ = 0 := hv'
      rw [h1, h2]; rfl
    rw [← hspan] at hv₀L
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv₀L
    exact ⟨c, hc⟩
  have tail : ∀ (k : ℕ) (Ys : Fin k → LevelField I f) (W : Set M), IsOpen W → z₀ ∈ W →
      (∀ z ∈ S ∩ W, ∃ N ∈ 𝓝 z, ∀ z' ∈ N, ∀ j,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' ((Ys j).Y z') = 0) →
      (∃ c : Fin k → ℝ, ∑ j, c j • (Ys j).Y z₀ = v₀) →
      ∃ Z : LevelField I f, Z.Y z₀ = v₀ ∧ ∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Z.Y z') = 0 := by
    rintro k Ys W hW hz₀W htanW ⟨c, hc⟩
    obtain ⟨t, χ, hχs, -, -, hχW, hχt, -, hχ1⟩ :=
      exists_finite_smoothPartition (I := I) (ι := Unit) (K := {z₀}) isCompact_singleton
        (U := fun _ => W) (fun _ => hW)
        (fun x hx => mem_iUnion.2 ⟨(), by rw [mem_singleton_iff.1 hx]; exact hz₀W⟩)
    have hsum : ∀ x, ∑ i ∈ t, χ i x = χ () x := by
      intro x
      rw [Finset.sum_subset (Finset.subset_univ t) (fun i _ hi => by rw [hχt i hi]; rfl),
        Fintype.sum_unique]
    have h1 : χ () z₀ = 1 := by
      rw [← hsum]
      exact (hχ1.filter_mono (nhds_le_nhdsSet (mem_singleton z₀))).self_of_nhds
    obtain ⟨Z, hZ⟩ := LevelField.exists_sum_smul (Finset.univ : Finset (Fin k))
      (χ := fun j x => c j * χ () x) (fun j _ => contMDiff_const.mul (hχs ())) Ys
    refine ⟨Z, ?_, ?_⟩
    · rw [hZ, ← hc]
      simp [h1]
    · intro z hz
      by_cases hzt : z ∈ tsupport (χ ())
      · obtain ⟨N, hN, hNt⟩ := htanW z ⟨hz, hχW () hzt⟩
        refine ⟨N, hN, fun z' hz' => ?_⟩
        rw [hZ, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hNt z' hz' j, smul_zero]
      · refine ⟨(tsupport (χ ()))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hzt,
          fun z' hz' => ?_⟩
        have h0 : χ () z' = 0 := image_eq_zero_of_notMem_tsupport hz'
        rw [hZ]
        simp [h0]
  by_cases hz₀S : z₀ ∈ S
  · obtain ⟨k, Ys, N, hN, htan, hc⟩ :=
      gen s G O (hO.mem_nhds (hSO hz₀S)) hG (hsub z₀ hz₀S) (hv₀G hz₀S)
    exact tail k Ys (interior N) isOpen_interior (mem_interior_iff_mem_nhds.2 hN)
      (fun z hz => ⟨N, mem_interior_iff_mem_nhds.1 hz.2, fun z' hz' j => htan z' hz' j⟩) hc
  · obtain ⟨k, Ys, -, -, -, hc⟩ := gen 0 (fun _ => 0) univ univ_mem contMDiffOn_const
      (fun w => ⟨0, map_zero _, by rw [map_zero]; exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩)
      (by rw [mfderiv_const]; rfl)
    exact tail k Ys Sᶜ hS.isOpen_compl hz₀S (fun z hz => absurd hz.1 hz.2) hc

theorem exists_levelField_approx (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ}
    {G : M → EuclideanSpace ℝ (Fin s)} {O S : Set M} (hO : IsOpen O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hsub : ∀ z ∈ S, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I z,
      mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z v = w)
    {m r : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K) {ψ : (Fin m → ℝ) → M}
    (hψ : ContinuousOn ψ K) (hψi : InjOn ψ K)
    (hreg : ∀ y ∈ K, mfderiv I 𝓘(ℝ, ℝ) f (ψ y) ≠ 0)
    {E : (Fin m → ℝ) → Fin r → (Fin n → ℝ)}
    (hEc : ∀ k, ContinuousOn (fun y => (⟨ψ y, E y k⟩ : TangentBundle I M)) K)
    (hEf : ∀ y ∈ K, ∀ k, mfderiv I 𝓘(ℝ, ℝ) f (ψ y) (E y k) = 0)
    (hEi : ∀ y ∈ K, LinearIndependent ℝ (E y))
    (hEs : ∀ y ∈ K, ∀ v : TangentSpace I (ψ y), mfderiv I 𝓘(ℝ, ℝ) f (ψ y) v = 0 →
      v ∈ Submodule.span ℝ (Set.range (E y)))
    {cf : (Fin m → ℝ) → Fin r → ℝ} (hcf : ContinuousOn cf K)
    (hcfS : ∀ y ∈ K, ψ y ∈ S →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (ψ y) (frameVec E y (cf y)) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y : LevelField I f,
      (∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Y.Y z') = 0) ∧
      ∀ y ∈ K, ∃ c' : Fin r → ℝ, Y.Y (ψ y) = frameVec E y c' ∧ ∀ k, |c' k - cf y k| < η := by
  classical
  have hloc : ∀ y₀ ∈ K, ∃ (Z : LevelField I f) (U : Set M), IsOpen U ∧ ψ y₀ ∈ U ∧
      (∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Z.Y z') = 0) ∧
      ∃ c : (Fin m → ℝ) → Fin r → ℝ, ∀ y ∈ K, Z.Y (ψ y) = frameVec E y (c y) ∧
        (ψ y ∈ U → ∀ k, |c y k - cf y k| < η) := by
    intro y₀ hy₀
    have hv₀ : mfderiv I 𝓘(ℝ, ℝ) f (ψ y₀)
        (frameVec E y₀ (cf y₀) : TangentSpace I (ψ y₀)) = 0 := by
      have h := map_sum (mfderiv I 𝓘(ℝ, ℝ) f (ψ y₀)) (fun k => cf y₀ k • E y₀ k) Finset.univ
      refine h.trans (Finset.sum_eq_zero fun k _ => ?_)
      have h2 := (mfderiv I 𝓘(ℝ, ℝ) f (ψ y₀)).map_smul (cf y₀ k) (E y₀ k)
      refine h2.trans ?_
      rw [hEf y₀ hy₀ k, smul_zero]
    obtain ⟨Z, hZ₀, hZS⟩ := exists_levelField_at hf hO hG hS hSO hsub (hreg y₀ hy₀)
      (frameVec E y₀ (cf y₀) : TangentSpace I (ψ y₀)) hv₀ (hcfS y₀ hy₀)
    have hZc : ContinuousOn (fun y => (⟨ψ y, Z.Y (ψ y)⟩ : TangentBundle I M)) K :=
      Z.smooth.continuous.comp_continuousOn hψ
    have hspan : ∀ y ∈ K, Z.Y (ψ y) ∈ Submodule.span ℝ (Set.range (E y)) := by
      intro y hy
      have h := Z.level (ψ y)
      unfold dfV at h
      exact hEs y hy _ h
    obtain ⟨c, hcc, hcE⟩ := exists_continuousOn_frameCoeff (I := I) hψ hEc hEi
      (v := fun y => Z.Y (ψ y)) hZc hspan
    have hc₀ : c y₀ = cf y₀ := by
      have h1 : ∑ k, (c y₀ k - cf y₀ k) • E y₀ k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        exact (hcE y₀ hy₀).trans hZ₀
      funext k
      have := Fintype.linearIndependent_iff.1 (hEi y₀ hy₀) _ h1 k
      linarith
    let T : Set (Fin r → ℝ) := ⋂ k, {d | |d k| < η}
    have hT : IsOpen T := isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_abs.comp (continuous_apply k)) continuous_const
    obtain ⟨V, hV, hVK⟩ := (continuousOn_iff'.1 (hcc.sub hcf)) T hT
    have hmemV : ∀ y ∈ K, y ∈ V ↔ ∀ k, |c y k - cf y k| < η := by
      intro y hy
      have h2 : y ∈ (c - cf) ⁻¹' T ∩ K ↔ y ∈ V ∩ K := by rw [hVK]
      simp only [Set.mem_inter_iff, Set.mem_preimage, T, Set.mem_iInter, Set.mem_ofPred_eq,
        Pi.sub_apply, hy, and_true] at h2
      exact h2.symm
    refine ⟨Z, (ψ '' (K \ V))ᶜ, ?_, ?_, hZS, c, fun y hy => ⟨(hcE y hy).symm, fun hyU => ?_⟩⟩
    · exact (((hK.diff hV).image_of_continuousOn (hψ.mono sdiff_subset)).isClosed).isOpen_compl
    · rintro ⟨y, ⟨hyK, hyV⟩, hyψ⟩
      have hyy := hψi hyK hy₀ hyψ
      subst hyy
      exact hyV ((hmemV y hyK).2 (fun k => by rw [hc₀, sub_self, abs_zero]; exact hη))
    · have hyV : y ∈ V := by
        by_contra h
        exact hyU ⟨y, ⟨hy, h⟩, rfl⟩
      exact (hmemV y hy).1 hyV
  choose Z U hUo hψU hZS c hc using hloc
  obtain ⟨t, χ, hχs, hχ0, -, hχU, -, -, hχ1⟩ := exists_finite_smoothPartition (I := I)
    (hK.image_of_continuousOn hψ) (U := fun j : K => U j.1 j.2) (fun j => hUo j.1 j.2) (by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hψU y hy⟩)
  obtain ⟨Y, hY⟩ := LevelField.exists_sum_smul t (fun j _ => hχs j) (fun j : K => Z j.1 j.2)
  refine ⟨Y, ?_, ?_⟩
  · intro z hz
    choose N hN hNZ using fun j : K => hZS j.1 j.2 z hz
    refine ⟨⋂ j ∈ t, N j, (Filter.biInter_finset_mem t).2 fun j _ => hN j, fun z' hz' => ?_⟩
    rw [hY, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_smul, hNZ j z' (mem_iInter₂.1 hz' j hj), smul_zero]
  · intro y hy
    have h1 : ∑ j ∈ t, χ j (ψ y) = 1 := hχ1.self_of_nhdsSet (ψ y) ⟨y, hy, rfl⟩
    refine ⟨∑ j ∈ t, χ j (ψ y) • c j.1 j.2 y, ?_, fun k => ?_⟩
    · rw [hY]
      simp only [frameVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
        mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hc j.1 j.2 y hy).1, frameVec]
      exact Finset.smul_sum (N := Fin n → ℝ)
    · have hk : (∑ j ∈ t, χ j (ψ y) • c j.1 j.2 y) k - cf y k =
          ∑ j ∈ t, χ j (ψ y) * (c j.1 j.2 y k - cf y k) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, h1, one_mul]
      rw [hk]
      obtain ⟨j₀, hj₀t, hj₀⟩ : ∃ j ∈ t, 0 < χ j (ψ y) := by
        by_contra hne
        push Not at hne
        have : ∑ j ∈ t, χ j (ψ y) ≤ 0 := Finset.sum_nonpos hne
        linarith
      have hlt : ∀ j, χ j (ψ y) ≠ 0 → |c j.1 j.2 y k - cf y k| < η := by
        intro j hj
        have hmem : ψ y ∈ U j.1 j.2 := hχU j (subset_tsupport _ (Function.mem_support.2 hj))
        exact (hc j.1 j.2 y hy).2 hmem k
      calc |∑ j ∈ t, χ j (ψ y) * (c j.1 j.2 y k - cf y k)|
          ≤ ∑ j ∈ t, |χ j (ψ y) * (c j.1 j.2 y k - cf y k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ t, χ j (ψ y) * |c j.1 j.2 y k - cf y k| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hχ0 j (ψ y))]
        _ < ∑ j ∈ t, χ j (ψ y) * η := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, hj₀t, ?_⟩
          · rcases eq_or_ne (χ j (ψ y)) 0 with h0 | h0
            · rw [h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hlt j h0).le (hχ0 j (ψ y))
          · exact mul_lt_mul_of_pos_left (hlt j₀ hj₀.ne') hj₀
        _ = η := by rw [← Finset.sum_mul, h1, one_mul]

theorem exists_levelField_along_arc (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ} {γ : ℝ → M}
    (hγ : Continuous γ) {t₀ t₁ : ℝ} (hinj : InjOn γ (Icc t₀ t₁))
    (hreg : ∀ t ∈ Icc t₀ t₁, mfderiv I 𝓘(ℝ, ℝ) f (γ t) ≠ 0)
    {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I (γ t),
      mfderiv I 𝓘(ℝ, ℝ) f (γ t) v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) v = w)
    {e : ℝ → EuclideanSpace ℝ (Fin s)} (he : ContinuousOn e (Icc t₀ t₁)) {η : ℝ} (hη : 0 < η) :
    ∃ Z : LevelField I f, ∀ t ∈ Icc t₀ t₁,
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (Z.Y (γ t))) - e t‖ < η := by
  classical
  have hZex : ∀ t : Icc t₀ t₁, ∃ Z : LevelField I f,
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (Z.Y (γ t)) :
        EuclideanSpace ℝ (Fin s)) = e t := by
    intro t
    obtain ⟨v, hvf, hvG⟩ := hsub t t.2 (e t)
    obtain ⟨Z, hZ, -⟩ := exists_levelField_at (I := I) (f := f) hf (G := G) (O := O)
      (S := (∅ : Set M)) hO hG isClosed_empty (empty_subset O)
      (fun z hz => absurd hz (notMem_empty z)) (hreg t t.2) v hvf
      (fun h => absurd h (notMem_empty _))
    exact ⟨Z, by rw [hZ]; exact hvG⟩
  choose Z hZ using hZex
  have hG1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) 1 G O := hG.of_le (by simp)
  have hcont : ∀ i : Icc t₀ t₁, ContinuousOn (fun t' : ℝ =>
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t'))) - e t'‖)
      (Icc t₀ t₁) := by
    intro i
    have h1 := continuousOn_mfderiv_apply (I := I) hO hG1
      (Y := (Z i).Y) (Z i).smooth.continuous.continuousOn
    have h2 : ContinuousOn (fun t' : ℝ =>
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t')) :
          EuclideanSpace ℝ (Fin s))) (Icc t₀ t₁) :=
      h1.comp hγ.continuousOn (fun t' ht' => hγO t' ht')
    exact (h2.sub he).norm
  let C : Icc t₀ t₁ → Set ℝ := fun i => Icc t₀ t₁ ∩ (fun t' : ℝ =>
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t'))) - e t'‖) ⁻¹'
        (Ici η)
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    isCompact_Icc.of_isClosed_subset
      ((hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  let V : Icc t₀ t₁ → Set M := fun i => (γ '' C i)ᶜ
  have hVo : ∀ i, IsOpen (V i) := fun i => ((hCc i).image hγ).isClosed.isOpen_compl
  have hV : ∀ i : Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, γ t' ∈ V i →
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t'))) - e t'‖ < η := by
    intro i t' ht' hV
    by_contra hlt
    exact hV ⟨t', ⟨ht', le_of_not_gt hlt⟩, rfl⟩
  have hKV : γ '' Icc t₀ t₁ ⊆ ⋃ i, V i := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_iUnion.2 ⟨⟨t, ht⟩, ?_⟩
    rintro ⟨c, ⟨hc, hcη⟩, hγc⟩
    have hct : c = t := hinj hc ht hγc
    subst hct
    have h0 := hZ ⟨c, ht⟩
    simp only [mem_preimage, mem_Ici] at hcη
    have h0' : (show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ c) ((Z ⟨c, ht⟩).Y (γ c))) = e c := h0
    change η ≤ ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ c) ((Z ⟨c, ht⟩).Y (γ c))) - e c‖ at hcη
    rw [h0', sub_self, norm_zero] at hcη
    linarith
  obtain ⟨T, χ, hχs, hχ0, -, hχV, -, -, hχ1⟩ :=
    exists_finite_smoothPartition (I := I) (isCompact_Icc.image hγ) hVo hKV
  obtain ⟨Y, hY⟩ := LevelField.exists_sum_smul T (fun i _ => hχs i) Z
  refine ⟨Y, fun t ht => ?_⟩
  have hsum1 : ∑ i ∈ T, χ i (γ t) = 1 := hχ1.self_of_nhdsSet (γ t) ⟨t, ht, rfl⟩
  have hexp : (show EuclideanSpace ℝ (Fin s) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (Y.Y (γ t))) - e t =
      ∑ i ∈ T, χ i (γ t) • ((show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))) - e t) := by
    have halg : ∀ a : Icc t₀ t₁ → EuclideanSpace ℝ (Fin s),
        ∑ i ∈ T, χ i (γ t) • a i - e t = ∑ i ∈ T, χ i (γ t) • (a i - e t) := by
      intro a
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [← halg (fun i => (show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))))]
    rw [hY (γ t), map_sum]
    simp only [map_smul]
    rfl
  rw [hexp]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  have hterm : ∀ i ∈ T, ‖χ i (γ t) • ((show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))) - e t)‖ ≤
        χ i (γ t) * η := by
    intro i _
    rw [norm_smul, Real.norm_of_nonneg (hχ0 i _)]
    rcases eq_or_lt_of_le (hχ0 i (γ t)) with h | h
    · rw [← h]; simp
    · refine mul_le_mul_of_nonneg_left (hV i t ht (hχV i ?_)).le h.le
      exact subset_tsupport _ (ne_of_gt h)
  have hpos : ∃ i ∈ T, 0 < χ i (γ t) := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have : ∑ i ∈ T, χ i (γ t) ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨i₀, hi₀, hi₀p⟩ := hpos
  have hlt : ∑ i ∈ T, ‖χ i (γ t) • ((show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))) - e t)‖ <
        ∑ i ∈ T, χ i (γ t) * η := by
    refine Finset.sum_lt_sum hterm ⟨i₀, hi₀, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (hχ0 i₀ _)]
    exact mul_lt_mul_of_pos_left (hV i₀ t ht (hχV i₀ (subset_tsupport _ (ne_of_gt hi₀p)))) hi₀p
  rwa [← Finset.sum_mul, hsum1, one_mul] at hlt

theorem exists_levelField_arc (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ} (hs : 2 ≤ s)
    {γ : ℝ → M} (hγ : Continuous γ) {t₀ t₁ δ : ℝ} (hδ : 0 < δ) (ht : t₀ + δ < t₁ - δ)
    (hinj : InjOn γ (Icc t₀ t₁)) (hreg : ∀ t ∈ Icc t₀ t₁, mfderiv I 𝓘(ℝ, ℝ) f (γ t) ≠ 0)
    {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I (γ t),
      mfderiv I 𝓘(ℝ, ℝ) f (γ t) v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) v = w)
    (X₁ X₂ : LevelField I f)
    (hX₁ : ∀ t ∈ Icc t₀ (t₀ + δ),
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₁.Y (γ t)) ≠ 0)
    (hX₂ : ∀ t ∈ Icc (t₁ - δ) t₁,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₂.Y (γ t)) ≠ 0) :
    ∃ X : LevelField I f,
      (∀ t ∈ Icc t₀ t₁, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X.Y (γ t)) ≠ 0) ∧
      (∃ V₁ ∈ nhdsSet (γ '' Icc t₀ (t₀ + δ / 2)), ∀ x ∈ V₁, X.Y x = X₁.Y x) ∧
      ∃ V₂ ∈ nhdsSet (γ '' Icc (t₁ - δ / 2) t₁), ∀ x ∈ V₂, X.Y x = X₂.Y x := by
  classical
  set A : Set ℝ := Icc t₀ t₁ with hA
  have hG1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) 1 G O := hG.of_le (by simp)
  set e₁ : ℝ → EuclideanSpace ℝ (Fin s) := fun t =>
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₁.Y (γ t)) : EuclideanSpace ℝ (Fin s))
    with he₁
  set e₂ : ℝ → EuclideanSpace ℝ (Fin s) := fun t =>
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₂.Y (γ t)) : EuclideanSpace ℝ (Fin s))
    with he₂
  have hsub₁ : Icc t₀ (t₀ + δ) ⊆ A := Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : Icc (t₁ - δ) t₁ ⊆ A := Icc_subset_Icc (by linarith) le_rfl
  have he₁c : ContinuousOn e₁ (Icc t₀ (t₀ + δ)) := by
    have h := continuousOn_mfderiv_apply hO hG1 (Y := X₁.Y) X₁.smooth.continuous.continuousOn
    exact h.comp hγ.continuousOn (fun t ht => hγO t (hsub₁ ht))
  have he₂c : ContinuousOn e₂ (Icc (t₁ - δ) t₁) := by
    have h := continuousOn_mfderiv_apply hO hG1 (Y := X₂.Y) X₂.smooth.continuous.continuousOn
    exact h.comp hγ.continuousOn (fun t ht => hγO t (hsub₂ ht))
  obtain ⟨e, hec, hene, hee₁, hee₂⟩ :=
    exists_nonvanishing_path hs hδ ht he₁c he₂c hX₁ hX₂
  have hAne : A.Nonempty := ⟨t₀, le_rfl, by linarith⟩
  obtain ⟨tm, htm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hAne (continuous_norm.comp_continuousOn hec)
  set μ : ℝ := ‖e tm‖ with hμ
  have hμpos : 0 < μ := norm_pos_iff.mpr (hene tm htm)
  have hμle : ∀ t ∈ A, μ ≤ ‖e t‖ := fun t ht => hmin ht
  obtain ⟨Z, hZ⟩ := exists_levelField_along_arc hf hγ hinj hreg hO hγO hG hsub hec hμpos
  set K₁ : Set M := γ '' Icc t₀ (t₀ + δ / 2) with hK₁
  set K₂ : Set M := γ '' Icc (t₁ - δ / 2) t₁ with hK₂
  set L₁ : Set M := γ '' Icc (t₀ + 3 * δ / 4) t₁ with hL₁
  set L₂ : Set M := γ '' Icc t₀ (t₁ - 3 * δ / 4) with hL₂
  have hK₁c : IsCompact K₁ := isCompact_Icc.image hγ
  have hK₂c : IsCompact K₂ := isCompact_Icc.image hγ
  have hL₁c : IsCompact L₁ := isCompact_Icc.image hγ
  have hL₂c : IsCompact L₂ := isCompact_Icc.image hγ
  have hdisj₁ : Disjoint K₁ L₁ := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (show b ∈ A from ⟨by linarith [hb.1], hb.2⟩)
      (show a ∈ A from ⟨ha.1, by linarith [ha.2]⟩) hab
    linarith [ha.2, hb.1]
  have hdisj₂ : Disjoint K₂ L₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (show b ∈ A from ⟨hb.1, by linarith [hb.2]⟩)
      (show a ∈ A from ⟨by linarith [ha.1], ha.2⟩) hab
    linarith [ha.1, hb.2]
  have hK₂L₁ : K₂ ⊆ L₁ := image_mono (Icc_subset_Icc (by linarith) le_rfl)
  obtain ⟨U₁, U₁', hU₁o, hU₁'o, hKU₁, hLU₁', hUU₁⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK₁c hL₁c hdisj₁
  obtain ⟨U₂, U₂', hU₂o, hU₂'o, hKU₂, hLU₂', hUU₂⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK₂c hL₂c hdisj₂
  set W₁ : Set M := U₁ with hW₁
  set W₂ : Set M := U₂ ∩ U₁' with hW₂
  have hW₁o : IsOpen W₁ := hU₁o
  have hW₂o : IsOpen W₂ := hU₂o.inter hU₁'o
  have hKW₁ : K₁ ⊆ W₁ := hKU₁
  have hKW₂ : K₂ ⊆ W₂ := subset_inter hKU₂ (hK₂L₁.trans hLU₁')
  have hWW : ∀ x, x ∈ W₁ → x ∉ W₂ := fun x h1 h2 =>
    Set.disjoint_left.mp hUU₁ h1 h2.2
  have hW₁A : ∀ t ∈ A, γ t ∈ W₁ → t ∈ Icc t₀ (t₀ + δ) := by
    intro t ht hγt
    refine ⟨ht.1, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hL : γ t ∈ L₁ := ⟨t, ⟨by linarith, ht.2⟩, rfl⟩
    exact Set.disjoint_left.mp hUU₁ hγt (hLU₁' hL)
  have hW₂A : ∀ t ∈ A, γ t ∈ W₂ → t ∈ Icc (t₁ - δ) t₁ := by
    intro t ht hγt
    refine ⟨?_, ht.2⟩
    by_contra hlt
    rw [not_le] at hlt
    have hL : γ t ∈ L₂ := ⟨t, ⟨ht.1, by linarith⟩, rfl⟩
    exact Set.disjoint_left.mp hUU₂ hγt.1 (hLU₂' hL)
  have hbump : ∀ (K W : Set M), IsCompact K → IsOpen W → K ⊆ W →
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
        (∀ x, x ∉ W → χ x = 0) ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
    intro K W hK hW hKW
    obtain ⟨t, χ', hχs, hχn, -, hχW, -, hχ1, hχK⟩ :=
      exists_finite_smoothPartition (I := I) (ι := Unit) hK (U := fun _ => W) (fun _ => hW)
        (fun x hx => mem_iUnion.2 ⟨(), hKW hx⟩)
    refine ⟨fun x => ∑ i ∈ t, χ' i x, contMDiff_finsetSum fun i _ => hχs i,
      fun x => Finset.sum_nonneg fun i _ => hχn i x, hχ1, ?_, hχK⟩
    intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx (hχW i h)
  obtain ⟨χ₁, hχ₁s, hχ₁n, hχ₁1, hχ₁W, hχ₁K⟩ := hbump K₁ W₁ hK₁c hW₁o hKW₁
  obtain ⟨χ₂, hχ₂s, hχ₂n, hχ₂1, hχ₂W, hχ₂K⟩ := hbump K₂ W₂ hK₂c hW₂o hKW₂
  obtain ⟨X, hX⟩ := LevelField.exists_sum_smul (Finset.univ : Finset (Fin 3))
    (χ := ![χ₁, χ₂, fun x => 1 - χ₁ x - χ₂ x]) (by
      intro i _
      fin_cases i
      · exact hχ₁s
      · exact hχ₂s
      · exact (contMDiff_const.sub hχ₁s).sub hχ₂s) ![X₁, X₂, Z]
  have hXe : ∀ x, X.Y x = χ₁ x • X₁.Y x + χ₂ x • X₂.Y x + (1 - χ₁ x - χ₂ x) • Z.Y x := by
    intro x
    rw [hX x, Fin.sum_univ_three]
    rfl
  refine ⟨X, ?_, ?_, ?_⟩
  · intro t ht
    set L := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) with hL
    set a := χ₁ (γ t)
    set b := χ₂ (γ t)
    set w : EuclideanSpace ℝ (Fin s) := L (Z.Y (γ t)) with hw
    have hv : (L (X.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = a • e t + b • e t + (1 - a - b) • w := by
      rw [hXe, map_add, map_add, map_smul, map_smul, map_smul]
      have h1 : a • (L (X₁.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = a • e t := by
        by_cases ha : a = 0
        · rw [ha, zero_smul, zero_smul]
          rfl
        · have hmem : γ t ∈ W₁ := by
            by_contra hn
            exact ha (hχ₁W _ hn)
          rw [hee₁ (hW₁A t ht hmem)]
          rfl
      have h2 : b • (L (X₂.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = b • e t := by
        by_cases hb : b = 0
        · rw [hb, zero_smul, zero_smul]
          rfl
        · have hmem : γ t ∈ W₂ := by
            by_contra hn
            exact hb (hχ₂W _ hn)
          rw [hee₂ (hW₂A t ht hmem)]
          rfl
      rw [← h1, ← h2]
      rfl
    have hab : a = 0 ∨ b = 0 := by
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have hmem : γ t ∈ W₁ := by
          by_contra hn
          exact ha (hχ₁W _ hn)
        exact hχ₂W _ (hWW _ hmem)
    have ha0 : 0 ≤ a := hχ₁n _
    have hb0 : 0 ≤ b := hχ₂n _
    have ha1 : a ≤ 1 := hχ₁1 _
    have hb1 : b ≤ 1 := hχ₂1 _
    have hc0 : 0 ≤ 1 - a - b := by rcases hab with h | h <;> rw [h] <;> linarith
    have hc1 : 1 - a - b ≤ 1 := by linarith
    have hZt : ‖w - e t‖ < μ := hZ t ht
    have hdiff : (a • e t + b • e t + (1 - a - b) • w) - e t = (1 - a - b) • (w - e t) := by
      rw [smul_sub]
      module
    have hnorm : ‖(a • e t + b • e t + (1 - a - b) • w) - e t‖ < ‖e t‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hc0]
      calc (1 - a - b) * ‖w - e t‖ ≤ 1 * ‖w - e t‖ :=
            mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
        _ = ‖w - e t‖ := one_mul _
        _ < μ := hZt
        _ ≤ ‖e t‖ := hμle t ht
    intro h0
    change (L (X.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = 0 at h0
    rw [hv] at h0
    rw [h0] at hnorm
    have h' : ‖(0 : EuclideanSpace ℝ (Fin s)) - e t‖ < ‖e t‖ := hnorm
    rw [zero_sub, norm_neg] at h'
    exact lt_irrefl _ h'
  · refine ⟨{x | χ₁ x = 1} ∩ W₁, Filter.inter_mem hχ₁K (hW₁o.mem_nhdsSet.2 hKW₁), ?_⟩
    rintro x ⟨hx1, hxW⟩
    have hx2 : χ₂ x = 0 := hχ₂W _ (hWW _ hxW)
    change χ₁ x = 1 at hx1
    rw [hXe, hx1, hx2]
    simp
  · refine ⟨{x | χ₂ x = 1} ∩ W₂, Filter.inter_mem hχ₂K (hW₂o.mem_nhdsSet.2 hKW₂), ?_⟩
    rintro x ⟨hx1, hxW⟩
    have hx2 : χ₁ x = 0 := hχ₁W _ (fun h => hWW _ h hxW)
    change χ₂ x = 1 at hx1
    rw [hXe, hx1, hx2]
    simp

end WhitneyGeneric

end

end DifferentialGeometry.Topology
