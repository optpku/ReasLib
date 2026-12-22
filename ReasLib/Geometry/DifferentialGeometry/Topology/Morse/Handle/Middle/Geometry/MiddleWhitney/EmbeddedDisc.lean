/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.EuclideanModel
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.LevelGeometry
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.BoundaryArcs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# From a Whitney collar to an embedded disc

An angular coordinate and a reparametrization at the corners let the diameter and
semicircle strips glue to a collar. A continuous filling can then be smoothed and
put in general position while keeping a smaller collar fixed.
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

namespace GradientLikeStrip

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

structure WhitneyDisc (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (x₁ x₂ : M) where
  W : Set (Fin 2 → ℝ)
  isOpen_W : IsOpen W
  half_subset : whitneyHalf ⊆ W
  ψ : (Fin 2 → ℝ) → M
  smooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W
  immersion : ∀ y ∈ W, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)
  inj : InjOn ψ W
  level : ∀ y ∈ W, f (ψ y) = c
  memA : ∀ y ∈ W, ψ y ∈ D.leftSphere q hq ε c ↔ y 1 = 0
  memB : ∀ y ∈ W, ψ y ∈ D.rightSphere p hp ε c ↔ y 0 ^ 2 + y 1 ^ 2 = 1
  transA : ∀ y ∈ W, y 1 = 0 →
    fderiv ℝ (fun y => D.leftCoord q hq ε (ψ y)) y (Pi.single 1 1) ≠ 0
  transB : ∀ y ∈ W, y 0 ^ 2 + y 1 ^ 2 = 1 → fderiv ℝ (fun y => D.rightCoord p hp ε (ψ y)) y y ≠ 0
  corner₁ : ψ ![-1, 0] = x₁
  corner₂ : ψ ![1, 0] = x₂

structure IsWhitneyCollar (D : GradientLikeStrip I f a b crit) (c : ℝ) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) (ε : ℝ) (x₁ x₂ : M) (N : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M) : Prop where
  isOpen_N : IsOpen N
  smooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ N
  immersion : ∀ y ∈ N, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)
  inj : InjOn ψ N
  level : ∀ y ∈ N, f (ψ y) = c
  memA : ∀ y ∈ N, ψ y ∈ D.leftSphere q hq ε c ↔ y 1 = 0
  memB : ∀ y ∈ N, ψ y ∈ D.rightSphere p hp ε c ↔ y 0 ^ 2 + y 1 ^ 2 = 1
  transA : ∀ y ∈ N, y 1 = 0 →
    fderiv ℝ (fun y => D.leftCoord q hq ε (ψ y)) y (Pi.single 1 1) ≠ 0
  transB : ∀ y ∈ N, y 0 ^ 2 + y 1 ^ 2 = 1 → fderiv ℝ (fun y => D.rightCoord p hp ε (ψ y)) y y ≠ 0
  corner₁ : ψ ![-1, 0] = x₁
  corner₂ : ψ ![1, 0] = x₂

theorem isWhitneyCollar_of_local (D : GradientLikeStrip I f a b crit) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) {ε c : ℝ} {x₁ x₂ : M} {N : Set (Fin 2 → ℝ)} {ψ : (Fin 2 → ℝ) → M}
    (hN : IsOpen N) (hinj : InjOn ψ N) (hx₁ : ψ ![-1, 0] = x₁) (hx₂ : ψ ![1, 0] = x₂)
    (hloc : ∀ y ∈ N, ∃ N' : Set (Fin 2 → ℝ), N' ⊆ N ∧ IsOpen N' ∧ y ∈ N' ∧
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N' ψ) :
    D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ := by
  choose! N' hN'N hN'o hyN' hcol using hloc
  exact
    { isOpen_N := hN
      smooth := contMDiffOn_of_locally_contMDiffOn fun y hy =>
        ⟨N' y, hN'o y hy, hyN' y hy,
          (hcol y hy).smooth.mono (inter_subset_right)⟩
      immersion := fun y hy => (hcol y hy).immersion y (hyN' y hy)
      inj := hinj
      level := fun y hy => (hcol y hy).level y (hyN' y hy)
      memA := fun y hy => (hcol y hy).memA y (hyN' y hy)
      memB := fun y hy => (hcol y hy).memB y (hyN' y hy)
      transA := fun y hy h1 => (hcol y hy).transA y (hyN' y hy) h1
      transB := fun y hy h1 => (hcol y hy).transB y (hyN' y hy) h1
      corner₁ := hx₁
      corner₂ := hx₂ }

theorem isWhitneyCollar_of_cornerFormula (D : GradientLikeStrip I f a b crit) {p q : M}
    (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) {ε c : ℝ} {x x₁ x₂ : M} {U : Set (Fin (n - 1) → ℝ)}
    {φ : (Fin (n - 1) → ℝ) → M} (hφ : D.IsCornerChart c hp hq ε ℓ x U φ)
    {a' b' : Fin (n - 1) → ℝ} (ha : a' ≠ 0) (haL : ∀ j, ℓ ≤ j → coordN a' j = 0) (hb : b' ≠ 0)
    (hbR : ∀ j, j < ℓ → coordN b' j = 0) {N : Set (Fin 2 → ℝ)} (hN : IsOpen N)
    (hN0 : ∀ y ∈ N, y ≠ 0) {α : (Fin 2 → ℝ) → ℝ} (hα : ContDiffOn ℝ ∞ α N)
    (hα0 : ∀ y ∈ N, α y = 0 ↔ y 1 = 0)
    (hαd : ∀ y ∈ N, y 1 = 0 → fderiv ℝ α y (Pi.single 1 1) ≠ 0)
    (hinj : InjOn (fun y : Fin 2 → ℝ => ![α y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)]) N)
    (himm : ∀ y ∈ N, Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ =>
      ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y))
    (hU : ∀ y ∈ N, (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b' ∈ U)
    {ψ : (Fin 2 → ℝ) → M}
    (hψ : ∀ y ∈ N, ψ y = φ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b'))
    (hx₁ : ψ ![-1, 0] = x₁) (hx₂ : ψ ![1, 0] = x₂) :
    D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ := by
  classical
  have hcoord : ∀ (s t : ℝ) (j : ℕ),
      coordN (s • a' + t • b') j = s * coordN a' j + t * coordN b' j := by
    intro s t j
    unfold coordN
    split_ifs <;> simp
  have hcoordFin : ∀ (v : Fin (n - 1) → ℝ) (i : Fin (n - 1)), coordN v i = v i := by
    intro v i
    simp [coordN, i.isLt]
  have hcoord0 : ∀ j : ℕ, coordN (0 : Fin (n - 1) → ℝ) j = 0 := by
    intro j
    simp [coordN]
  obtain ⟨ja, hja, hja0⟩ : ∃ j, j < ℓ ∧ coordN a' j ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    refine ⟨i, ?_, by rw [hcoordFin]; simpa using hi⟩
    by_contra h
    exact hi (by rw [← hcoordFin a' i]; exact haL _ (not_lt.1 h))
  obtain ⟨jb, hjb, hjb0, hjbn⟩ : ∃ j, ℓ ≤ j ∧ coordN b' j ≠ 0 ∧ j < n - 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    refine ⟨i, ?_, by rw [hcoordFin]; simpa using hi, i.isLt⟩
    by_contra h
    exact hi (by rw [← hcoordFin b' i]; exact hbR _ (not_le.1 h))
  have hindep : ∀ s t : ℝ, s • a' + t • b' = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have h1 := congrArg (fun v => coordN v ja) h
    have h2 := congrArg (fun v => coordN v jb) h
    simp only [hcoord, hcoord0] at h1 h2
    rw [hbR ja hja] at h1
    rw [haL jb hjb] at h2
    constructor
    · have : s * coordN a' ja = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hja0
    · have : t * coordN b' jb = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hjb0
  have hpos : ∀ y ∈ N, 0 < y 0 ^ 2 + y 1 ^ 2 := by
    intro y hy
    rcases (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1))).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hN0 y hy
      have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      funext i
      fin_cases i <;> simp [h0, h1]
  have hs : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  have hrs : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) N :=
    fun y hy => (hs.contDiffAt.sqrt (hpos y hy).ne').contDiffWithinAt
  have hιs : ContDiffOn ℝ ∞
      (fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') N :=
    ((contDiffOn_const.sub hrs).smul contDiffOn_const).add (hα.smul contDiffOn_const)
  set L : (Fin 2 → ℝ) →L[ℝ] (Fin (n - 1) → ℝ) :=
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (-a') +
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight b' with hL
  have hLinj : Function.Injective L := by
    intro z w hzw
    have h0 : (-(z 1 - w 1)) • a' + (z 0 - w 0) • b' = 0 := by
      have : L z - L w = 0 := sub_eq_zero.2 hzw
      rw [← this, hL]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      module
    obtain ⟨e1, e0⟩ := hindep _ _ h0
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith
  have hιeq : (fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') =
      fun y => a' + L ![α y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)] := by
    funext y
    rw [hL]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  have hPd : ∀ y ∈ N,
      DifferentiableAt ℝ (fun y' : Fin 2 → ℝ => ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y := by
    intro y hy
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · simpa using (hα.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
    · simpa using (hrs.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hιd : ∀ y ∈ N, fderiv ℝ
      (fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') y =
      L.comp (fderiv ℝ (fun y' : Fin 2 → ℝ => ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y) := by
    intro y hy
    rw [hιeq]
    exact ((L.hasFDerivAt.comp y (hPd y hy).hasFDerivAt).const_add a').fderiv
  refine
    { isOpen_N := hN
      smooth := ?_
      immersion := ?_
      inj := ?_
      level := ?_
      memA := ?_
      memB := ?_
      transA := ?_
      transB := ?_
      corner₁ := hx₁
      corner₂ := hx₂ }
  · exact (hφ.smooth.comp hιs.contMDiffOn (fun y hy => hU y hy)).congr (fun y hy => hψ y hy)
  · intro y hy
    have hev : ψ =ᶠ[𝓝 y]
        (φ ∘ fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') :=
      Filter.eventually_of_mem (hN.mem_nhds hy) (fun y' hy' => hψ y' hy')
    have hφd := (hφ.smooth.contMDiffAt (hφ.isOpen_U.mem_nhds (hU y hy))).mdifferentiableAt
      (by simp)
    have hιd' := ((hιs.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_comp y hφd hιd', mfderiv_eq_fderiv, hιd y hy]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact (ContinuousLinearEquiv.injective _).comp ((hφ.immersion _ (hU y hy)).comp
      (hLinj.comp (himm y hy)))
  · intro y hy y' hy' h
    rw [hψ y hy, hψ y' hy'] at h
    have h2 := hφ.inj (hU y hy) (hU y' hy') h
    have h3 : (Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' +
        (α y - α y') • b' = 0 := by
      rw [← sub_eq_zero.2 h2]
      module
    obtain ⟨e1, e2⟩ := hindep _ _ h3
    apply hinj hy hy'
    change ![α y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)] = ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]
    rw [show α y = α y' by linarith,
      show Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) by linarith]
  · intro y hy
    rw [hψ y hy]
    exact hφ.level _ (hU y hy)
  · intro y hy
    rw [hψ y hy, hφ.memL _ (hU y hy), ← hα0 y hy]
    constructor
    · intro h
      have := h jb hjb
      rw [hcoord, haL jb hjb, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hjb0
    · intro h j hj
      rw [hcoord, haL j hj, h]
      ring
  · intro y hy
    rw [hψ y hy, hφ.memR _ (hU y hy), ← Real.sqrt_eq_one]
    constructor
    · intro h
      have := h ja hja
      rw [hcoord, hbR ja hja, mul_zero, add_zero] at this
      have := (mul_eq_zero.1 this).resolve_right hja0
      linarith
    · intro h j hj
      rw [hcoord, hbR j hj, h]
      ring
  · intro y hy hy1
    set B : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)) :=
      WithLp.toLp 2 (fun i : Fin (n - (D.chart q hq).k) => coordN b' (ℓ + i)) with hB
    have hev : (fun y => D.leftCoord q hq ε (ψ y)) =ᶠ[𝓝 y] fun y => α y • B := by
      filter_upwards [hN.mem_nhds hy] with y' hy'
      refine PiLp.ext fun i => ?_
      rw [hψ y' hy', hφ.coordL _ (hU y' hy'), hcoord, haL _ (Nat.le_add_right _ _), hB]
      simp
    have hαdiff : DifferentiableAt ℝ α y :=
      (hα.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_smul_const hαdiff, ContinuousLinearMap.smulRight_apply]
    refine smul_ne_zero (hαd y hy hy1) ?_
    intro hB0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)) =>
      v.ofLp ⟨jb - ℓ, by rw [hkq]; omega⟩) hB0
    simp only [hB, PiLp.toLp_apply, PiLp.zero_apply] at this
    rw [Nat.add_sub_cancel' hjb] at this
    exact hjb0 this
  · intro y hy hy1
    set A : EuclideanSpace ℝ (Fin (D.chart p hp).k) :=
      WithLp.toLp 2 (fun i : Fin (D.chart p hp).k => coordN a' i) with hA
    have hev : (fun y => D.rightCoord p hp ε (ψ y)) =ᶠ[𝓝 y]
        fun y => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • A := by
      filter_upwards [hN.mem_nhds hy] with y' hy'
      refine PiLp.ext fun i => ?_
      rw [hψ y' hy', hφ.coordR _ (hU y' hy'), hcoord, hbR _ (hkp ▸ i.isLt), hA]
      simp
    have hsD : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2)
        ((2 * y 0) • ContinuousLinearMap.proj 0 + (2 * y 1) • ContinuousLinearMap.proj 1 :
          (Fin 2 → ℝ) →L[ℝ] ℝ) y := by
      have := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).pow 2).add
        ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).pow 2)
      convert this using 1
      ext v
      simp
    have h1D := (hsD.sqrt (by rw [hy1]; norm_num)).const_sub 1
    have h1d : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y :=
      h1D.differentiableAt
    rw [hev.fderiv_eq, fderiv_smul_const h1d, ContinuousLinearMap.smulRight_apply, h1D.fderiv]
    refine smul_ne_zero ?_ ?_
    · simp only [neg_apply, smul_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hy1,
        Real.sqrt_one]
      nlinarith [hy1]
    · intro hA0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (D.chart p hp).k) =>
        v.ofLp ⟨ja, by rw [hkp]; exact hja⟩) hA0
      simp only [hA, PiLp.toLp_apply, PiLp.zero_apply] at this
      exact hja0 this

theorem diameterStrip_middle (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ε c : ℝ} (hv : D.sardValid ε p hq hp)
    (hc₁ : f p + ε < c) (hc₂ : c < f q - ε) {γA : ℝ → M} (hγA : ContMDiff 𝓘(ℝ, ℝ) I ∞ γA)
    (hmemA : ∀ t ∈ Icc (-1 : ℝ) 1, γA t ∈ D.leftSphere q hq ε c ∧
      (γA t ∈ D.rightSphere p hp ε c ↔ t = -1 ∨ t = 1))
    (X : LevelField I f)
    (htr : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (γA t)
        (X.Y (γA t)) ≠ 0)
    {Ω : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) {σ τ : (Fin 2 → ℝ) → ℝ}
    (hψ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ (fun y => X.flow (τ y) (γA (σ y))) Ω)
    (hτ0 : ∀ y ∈ Ω, τ y = 0 ↔ y 1 = 0)
    (hbd : ∀ y ∈ Ω, |σ y - y 0| ≤ |y 1| ∧ |τ y| ≤ 2 * |y 1|)
    (hτd : ∀ y ∈ Ω, y 1 = 0 → fderiv ℝ τ y (Pi.single 1 1) ≠ 0)
    (hder : ∀ y ∈ Ω, τ y = 0 → ∀ v : Fin 2 → ℝ,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γA (σ y'))) y v =
        fderiv ℝ σ y v • (mfderiv 𝓘(ℝ, ℝ) I γA (σ y) 1 : TangentSpace I (γA (σ y))) +
          fderiv ℝ τ y v • X.Y (γA (σ y)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ y ∈ Ω, |y 0| ≤ 1 - κ → |y 1| < r →
      (X.flow (τ y) (γA (σ y)) ∈ D.leftSphere q hq ε c ↔ y 1 = 0) ∧
      X.flow (τ y) (γA (σ y)) ∉ D.rightSphere p hp ε c ∧ y 0 ^ 2 + y 1 ^ 2 ≠ 1 ∧
      (y 1 = 0 → fderiv ℝ (fun y' => D.leftCoord q hq ε (X.flow (τ y') (γA (σ y')))) y
        (Pi.single 1 1) ≠ 0) := by
  obtain ⟨hε, -, -, hrmp, hrmq, -, hUv⟩ := hv
  have hp0 : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hq0 : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hac : a ≤ c := by linarith [hp0.1]
  have hcb : c ≤ b := by linarith [hq0.2]
  have hrmq2 : 2 * ε < D.rm q hq ^ 2 := by linarith
  have hU : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUv y ⟨by linarith [hy.1], hy.2⟩
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h1 : D.rm q hq ≤ (D.chart q hq).R := (D.hrm q hq).2
    have h0 : 0 < D.rm q hq := D.rm_pos q hq
    nlinarith
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by
    have h1 : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
    have h0 : 0 < D.rm p hp := D.rm_pos p hp
    nlinarith
  have hSLlev : D.leftSphere q hq ε c ⊆ f ⁻¹' {c} :=
    D.leftSphere_subset_level hf q hq hRq ⟨hac, hcb⟩ (fun y hy x hx =>
      hU y (by rwa [uIcc_of_ge hc₂.le] at hy) x hx)
  obtain ⟨O, hO, hSO, hG, -⟩ := D.leftCoord_submersion hf hq hε hrmq2 hac hc₂.le hU
  have hG0 : ∀ t ∈ Icc (-1 : ℝ) 1, D.leftCoord q hq ε (γA t) = 0 := fun t ht =>
    ((D.mem_leftSphere_iff_coord hf hq hε hrmq2 hac hc₂.le hU (hSLlev (hmemA t ht).1)).1
      (hmemA t ht).1).1
  have hγO : ∀ t ∈ Icc (-1 : ℝ) 1, γA t ∈ O := fun t ht => hSO (hmemA t ht).1
  obtain ⟨η₁, hη₁, hK5⟩ := exists_flowStrip_zero_iff X hγA.continuous hO hγO hG hG0 htr
  have hSRc : IsClosed (D.rightSphere p hp ε c) := (D.isCompact_rightSphere p hp hRp c).isClosed
  obtain ⟨η₂, hη₂, hK8⟩ := X.exists_flow_mem hγA.continuous
    (isCompact_Icc (a := -1 + κ) (b := 1 - κ)) hSRc.isOpen_compl (fun t ht => by
      have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      intro hmem
      rcases ((hmemA t ht').2).1 hmem with h | h <;> linarith [ht.1, ht.2])
  have hflow0 : ∀ x, X.flow 0 x = x := fun x => by
    unfold LevelField.flow
    exact DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  refine ⟨min (κ / 2) (min (η₁ / 2) (η₂ / 2)), by positivity, ?_⟩
  intro y hy hy0 hy1
  have hr1 : |y 1| < κ / 2 := lt_of_lt_of_le hy1 (min_le_left _ _)
  have hr2 : |y 1| < η₁ / 2 :=
    lt_of_lt_of_le hy1 ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : |y 1| < η₂ / 2 :=
    lt_of_lt_of_le hy1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hbσ, hbτ⟩ := hbd y hy
  have hσ1 := abs_le.1 hbσ
  have hy0' := abs_le.1 hy0
  have hy1' := abs_lt.1 hr1
  have hσo : σ y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hσ : σ y ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hσo
  have hτ : τ y ∈ Ioo (-η₁) η₁ := by
    have := abs_lt.1 (lt_of_le_of_lt hbτ (by linarith : 2 * |y 1| < η₁))
    exact ⟨this.1, this.2⟩
  obtain ⟨hzO, hzG⟩ := hK5 (σ y) hσ (τ y) hτ
  have hfz : f (X.flow (τ y) (γA (σ y))) = c := by
    rw [X.comp_flow hf]
    exact hSLlev (hmemA _ hσ).1
  refine ⟨⟨fun hmem => ?_, fun h1 => ?_⟩, ?_, ?_, fun h1 => ?_⟩
  · have h := ((D.mem_leftSphere_iff_coord hf hq hε hrmq2 hac hc₂.le hU hfz).1 hmem).1
    exact (hτ0 y hy).1 (hzG.1 h)
  · rw [(hτ0 y hy).2 h1, hflow0]
    exact (hmemA _ hσ).1
  · exact hK8 (σ y) (y 0) ⟨by linarith, by linarith⟩ (lt_of_le_of_lt hbσ (by linarith))
      (τ y) (lt_of_le_of_lt hbτ (by linarith))
  · intro hsq
    have h0 : y 0 ^ 2 ≤ (1 - κ) ^ 2 := by nlinarith
    have h1 : y 1 ^ 2 < (κ / 2) ^ 2 := by nlinarith
    nlinarith
  · have hτ0' : τ y = 0 := (hτ0 y hy).2 h1
    have hψy : X.flow (τ y) (γA (σ y)) = γA (σ y) := by rw [hτ0', hflow0]
    have hψd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I
        (fun y' => X.flow (τ y') (γA (σ y'))) y :=
      (hψ.mdifferentiableOn (by simp)).mdifferentiableAt (hΩ.mem_nhds hy)
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (X.flow (τ y) (γA (σ y))) :=
      (hG.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds hzO)
    have hcomp := mfderiv_comp y hGd hψd
    rw [mfderiv_eq_fderiv] at hcomp
    have hval : fderiv ℝ (fun y' => D.leftCoord q hq ε (X.flow (τ y') (γA (σ y')))) y
        (Pi.single 1 1) =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε)
          (X.flow (τ y) (γA (σ y)))
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I (fun y' => X.flow (τ y') (γA (σ y'))) y
            (Pi.single 1 1)) := by
      have := congrArg (fun L => L (Pi.single 1 1)) hcomp
      exact this
    have hγz : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (γA (σ y))
        (mfderiv 𝓘(ℝ, ℝ) I γA (σ y) 1 : TangentSpace I (γA (σ y))) = 0 := by
      have hGd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
          (D.leftCoord q hq ε) (γA (σ y)) :=
        (hG.mdifferentiableOn (by simp)).mdifferentiableAt (hO.mem_nhds (hγO _ hσ))
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γA (σ y) := hγA.mdifferentiableAt (by simp)
      have hc := mfderiv_comp (σ y) hGd' hγd
      rw [mfderiv_eq_fderiv] at hc
      have hev : (D.leftCoord q hq ε ∘ γA) =ᶠ[𝓝 (σ y)] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hσo.1 hσo.2] with t ht
        exact hG0 t (Ioo_subset_Icc_self ht)
      have h0 : fderiv ℝ (D.leftCoord q hq ε ∘ γA) (σ y) = 0 := by
        rw [hev.fderiv_eq]
        exact fderiv_const_apply 0
      have h2 : (fderiv ℝ (D.leftCoord q hq ε ∘ γA) (σ y)) 1 = 0 := by
        rw [h0]
        rfl
      exact (DFunLike.congr_fun hc 1).symm.trans h2
    rw [hval]
    rw [hψy]
    have key : ∀ w : TangentSpace I (γA (σ y)),
        w = fderiv ℝ σ y (Pi.single 1 1) •
            (mfderiv 𝓘(ℝ, ℝ) I γA (σ y) 1 : TangentSpace I (γA (σ y))) +
          fderiv ℝ τ y (Pi.single 1 1) • X.Y (γA (σ y)) →
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε)
          (γA (σ y)) w ≠ 0 := by
      rintro w rfl
      rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
        ContinuousLinearMap.map_smul, hγz, smul_zero, zero_add]
      exact smul_ne_zero (hτd y hy h1) (htr _ hσ)
    exact key _ (hder y hy hτ0' (Pi.single 1 1))

theorem circleStrip_middle (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ε c : ℝ} (hv : D.sardValid ε p hq hp)
    (hc₁ : f p + ε < c) (hc₂ : c < f q - ε) {γB : ℝ → M} (hγB : ContMDiff 𝓘(ℝ, ℝ) I ∞ γB)
    (hmemB : ∀ t ∈ Icc (0 : ℝ) Real.pi, γB t ∈ D.rightSphere p hp ε c ∧
      (γB t ∈ D.leftSphere q hq ε c ↔ t = 0 ∨ t = Real.pi))
    (X' : LevelField I f)
    (htr : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (γB t)
        (X'.Y (γB t)) ≠ 0)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞
      (fun y => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)))
      {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1})
    (hder : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 1 → ∀ v : Fin 2 → ℝ,
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) I
          (fun y' => X'.flow (1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) (γB (whitneyAngle y'))) y v =
        fderiv ℝ whitneyAngle y v •
            (mfderiv 𝓘(ℝ, ℝ) I γB (whitneyAngle y) 1 : TangentSpace I (γB (whitneyAngle y))) +
          fderiv ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y v •
            X'.Y (γB (whitneyAngle y)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r → κ ≤ whitneyAngle y →
      whitneyAngle y ≤ Real.pi - κ →
      (X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) ∈
          D.rightSphere p hp ε c ↔ y 0 ^ 2 + y 1 ^ 2 = 1) ∧
      X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) ∉
        D.leftSphere q hq ε c ∧ y 1 ≠ 0 ∧
      (y 0 ^ 2 + y 1 ^ 2 = 1 → fderiv ℝ (fun y' => D.rightCoord p hp ε
        (X'.flow (1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) (γB (whitneyAngle y')))) y y ≠ 0) := by
  obtain ⟨hε, -, -, hrmp, hrmq, -, hUv⟩ := hv
  have hq0 : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hp0 : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hrmRp : D.rm p hp ≤ (D.chart p hp).R := (D.hrm p hp).2
  have hrmRq : D.rm q hq ≤ (D.chart q hq).R := (D.hrm q hq).2
  have hrm0p := D.rm_pos p hp
  have hrm0q := D.rm_pos q hq
  have hRp : 2 * ε ≤ (D.chart p hp).R ^ 2 := by nlinarith
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by nlinarith
  have hU : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx := fun y hy =>
    hUv y ⟨hy.1, hy.2.trans hc₂.le⟩
  have hcb : c ≤ b := by linarith [hq0.2]
  have hlevel : ∀ z ∈ D.rightSphere p hp ε c, f z = c := fun z hz =>
    D.rightSphere_subset_level hf p hp hRp ⟨by linarith [hp0.1], hcb⟩
      (by rw [uIcc_of_le (by linarith)]; exact hU) hz
  obtain ⟨O, hOo, hSO, hGO, -⟩ :=
    D.rightCoord_submersion hf hp hε (by linarith) hc₁.le hcb hU
  have hmemR : ∀ z, f z = c → (z ∈ D.rightSphere p hp ε c ↔ D.rightCoord p hp ε z = 0 ∧
      D.flow (c - (f p + ε)) z ∈ (D.chart p hp).χ '' {w | morseNorm n w < D.rm p hp}) :=
    fun z hz => D.mem_rightSphere_iff_coord hf hp hε (by linarith) hc₁.le hcb hU hz
  have hJsub : ∀ t ∈ Icc κ (Real.pi - κ), t ∈ Icc (0 : ℝ) Real.pi := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSRγ : ∀ t ∈ Icc κ (Real.pi - κ), γB t ∈ D.rightSphere p hp ε c := fun t ht =>
    (hmemB t (hJsub t ht)).1
  obtain ⟨η₁, hη₁, hK5⟩ := exists_flowStrip_zero_iff X' hγB.continuous hOo
    (fun t ht => hSO (hSRγ t ht)) hGO
    (fun t ht => ((hmemR _ (hlevel _ (hSRγ t ht))).1 (hSRγ t ht)).1)
    (fun t ht => htr t (hJsub t ht))
  obtain ⟨η₂, hη₂, hK8W⟩ := X'.exists_flow_mem hγB.continuous (isCompact_Icc (a := κ)
    (b := Real.pi - κ)) ((D.isOpen_modelBall p hp).preimage (D.continuous_flow _))
    (fun t ht => ((hmemR _ (hlevel _ (hSRγ t ht))).1 (hSRγ t ht)).2)
  obtain ⟨η₃, hη₃, hK8L⟩ := X'.exists_flow_mem hγB.continuous (isCompact_Icc (a := κ)
    (b := Real.pi - κ)) (D.isCompact_leftSphere q hq hRq c).isClosed.isOpen_compl
    (fun t ht => by
      intro hmem
      rcases (hmemB t (hJsub t ht)).2.1 hmem with h | h
      · linarith [ht.1]
      · linarith [ht.2])
  refine ⟨min (min η₁ η₂) (min η₃ (1 / 2)), by positivity, ?_⟩
  intro y hy hr hθ1 hθ2
  have hΩo : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨-, -, -, hpol, -, hθd⟩ := whitneyAngle_spec
  set s := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hs_def
  set θ := whitneyAngle y with hθ_def
  have hθJ : θ ∈ Icc κ (Real.pi - κ) := ⟨hθ1, hθ2⟩
  have hr1 : |1 - s| < η₁ := hr.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr2 : |1 - s| < η₂ := hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr3 : |1 - s| < η₃ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : |1 - s| < 1 / 2 := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hK5y := hK5 θ hθJ (1 - s) ⟨(abs_lt.1 hr1).1, (abs_lt.1 hr1).2⟩
  have hflev : f (X'.flow (1 - s) (γB θ)) = c :=
    (X'.comp_flow hf _ _).trans (hlevel _ (hSRγ θ hθJ))
  have hs1 : s = 1 ↔ y 0 ^ 2 + y 1 ^ 2 = 1 := Real.sqrt_eq_one
  have hθ0 : θ ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨?_, hK8L θ θ hθJ (by simpa using hη₃) _ hr3, ?_, ?_⟩
  · rw [hmemR _ hflev, ← hs1]
    constructor
    · rintro ⟨h0, -⟩
      have := hK5y.2.1 h0
      linarith
    · intro h
      exact ⟨hK5y.2.2 (by linarith), hK8W θ θ hθJ (by simpa using hη₂) _ hr2⟩
  · have hspos : 0 < s := by
      have := (abs_lt.1 hr4).2
      linarith
    rw [(hpol y hy).2.2]
    exact (mul_pos hspos (Real.sin_pos_of_pos_of_lt_pi hθ0.1 hθ0.2)).ne'
  · intro h1
    have hs1' : s = 1 := hs1.2 h1
    let ψ' : (Fin 2 → ℝ) → M := fun y' =>
      X'.flow (1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) (γB (whitneyAngle y'))
    have hψy : ψ' y = γB θ := by
      change X'.flow (1 - s) (γB θ) = γB θ
      rw [hs1', sub_self]
      exact DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ _
    have hψd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℝ) I ψ' y :=
      (hψ.contMDiffAt (hΩo.mem_nhds hy)).mdifferentiableAt (by simp)
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (γB θ) :=
      (hGO.contMDiffAt (hOo.mem_nhds (hSO (hSRγ θ hθJ)))).mdifferentiableAt (by simp)
    have hGd' : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (ψ' y) := hψy ▸ hGd
    have hτd : fderiv ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y y = -1 := by
      have hfun : (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) =
          fun y' => 1 - Real.sqrt (y' 0 * y' 0 + y' 1 * y' 1) := by
        funext y'
        ring_nf
      have ha := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 y
      have hb := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 y
      have hsq : HasFDerivAt (fun y' : Fin 2 → ℝ => y' 0 * y' 0 + y' 1 * y' 1) _ y :=
        (ha.mul ha).add (hb.mul hb)
      have h1' : y 0 * y 0 + y 1 * y 1 = 1 := by rw [← h1]; ring
      have hne : y 0 * y 0 + y 1 * y 1 ≠ 0 := by rw [h1']; norm_num
      have hd := ((hsq.sqrt hne).const_sub 1).fderiv
      rw [hfun, hd]
      simp only [neg_apply, smul_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h1',
        Real.sqrt_one]
      nlinarith [h1']
    have hchain : fderiv ℝ (fun y' => D.rightCoord p hp ε (ψ' y')) y y =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (ψ' y)
          (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ' y y) := by
      have hc := mfderiv_comp y hGd' hψd
      rw [mfderiv_eq_fderiv] at hc
      exact DFunLike.congr_fun hc y
    change fderiv ℝ (fun y' => D.rightCoord p hp ε (ψ' y')) y y ≠ 0
    rw [hchain, hder y hy hs1' y, (hθd y hy).2.1, hτd, zero_smul, zero_add, neg_one_smul]
    intro h0
    apply htr θ (hJsub θ hθJ)
    have key := (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε)
      (ψ' y)).map_neg (X'.Y (γB θ))
    erw [key, neg_eq_zero] at h0
    rw [hψy] at h0
    exact h0

theorem exists_diameterStrip (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ)
    (X : LevelField I f) {V₁ V₂ : Set (Fin (n - 1) → ℝ)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (h0V₁ : (0 : Fin (n - 1) → ℝ) ∈ V₁) (h0V₂ : (0 : Fin (n - 1) → ℝ) ∈ V₂) (hV₁U : V₁ ⊆ U₁)
    (hV₂U : V₂ ⊆ U₂)
    (hX₁ : ∀ z ∈ V₁, X.Y (φ₁ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₁ z b₁)
    (hX₂ : ∀ z ∈ V₂, X.Y (φ₂ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₂ z b₂)
    (htr : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (γA t)
        (X.Y (γA t)) ≠ 0) :
    ∃ ρ r₁ : ℝ, 0 < ρ ∧ 0 < r₁ ∧ ∃ (N : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M),
      {y | y ∈ whitneyHalf ∧ y 1 ≤ r₁} ⊆ N ∧ D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ ∧
      (∀ y ∈ N, dist y ![-1, 0] < ρ →
        ψ y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁)) ∧
      (∀ y ∈ N, dist y ![1, 0] < ρ →
        ψ y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂)) ∧
      ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc (-1 + κ) (1 - κ), γA t ∈ O) →
        ∃ r' > 0, ∀ y ∈ N, |y 1| < r' → |y 0| ≤ 1 - 2 * κ → ψ y ∈ O := by
  classical
  have _ : 6 ≤ n ∧ 2 ≤ ℓ ∧ ℓ + 3 ≤ n := ⟨h6, hℓ, hℓn⟩
  obtain ⟨hε, -, -, h8p, h8q, hpq, hU⟩ := id hv
  have hq0 : f q ∈ Ioo a b :=
    D.inStrip q hq ⟨0, (D.chart q hq).zero_mem_ball, (D.chart q hq).hχ0⟩
  have hp0 : f p ∈ Ioo a b :=
    D.inStrip p hp ⟨0, (D.chart p hp).zero_mem_ball, (D.chart p hp).hχ0⟩
  have hac : a ≤ c := by linarith [hp0.1]
  have hcb : c ≤ b := by linarith [hq0.2]
  have hrmq : 2 * ε < D.rm q hq ^ 2 := by linarith
  have hRq : 2 * ε ≤ (D.chart q hq).R ^ 2 := by
    have h1 := (D.hrm q hq).2
    have h2 : D.rm q hq ^ 2 ≤ (D.chart q hq).R ^ 2 :=
      pow_le_pow_left₀ (D.rm_pos q hq).le h1 2
    linarith
  have hUq : ∀ y, f y ∈ Icc c (f q - ε) → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy => hU y ⟨by linarith [hy.1], hy.2⟩
  have hlevS : D.leftSphere q hq ε c ⊆ f ⁻¹' {c} :=
    D.leftSphere_subset_level hf q hq hRq ⟨hac, hcb⟩ (fun y hy => by
      rw [uIcc_of_ge hc₂.le] at hy
      exact hUq y hy)
  obtain ⟨OL, hOL, hSOL, hGsm, -⟩ := leftCoord_submersion hf D hq hε hrmq hac hc₂.le hUq
  have hδ := harcs.hδ
  have hcoord_smul : ∀ (s : ℝ) (v : Fin (n - 1) → ℝ) (j : ℕ), coordN (s • v) j = s * coordN v j := by
    intro s v j
    unfold coordN
    split_ifs <;> simp
  have hG0 : ∀ t ∈ Ioo (-1 - δ) (1 + δ), D.leftCoord q hq ε (γA t) = 0 := by
    intro t ht
    by_cases h1 : t < -1
    · obtain ⟨hmem, heq⟩ := harcs.endA₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1])
      rw [heq]
      ext i
      rw [hφ₁.coordL _ hmem i, hcoord_smul, harcs.dirA.2.2.1 _ (Nat.le_add_right _ _), mul_zero]
      rfl
    by_cases h2 : 1 < t
    · obtain ⟨hmem, heq⟩ := harcs.endA₂ t (by rw [abs_lt]; constructor <;> linarith [ht.2])
      rw [heq]
      ext i
      rw [hφ₂.coordL _ hmem i, hcoord_smul, harcs.dirA.2.2.2 _ (Nat.le_add_right _ _), mul_zero]
      rfl
    have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨not_lt.1 h1, not_lt.1 h2⟩
    have hS := (harcs.memA t htI).1
    exact ((mem_leftSphere_iff_coord hf D hq hε hrmq hac hc₂.le hUq (hlevS hS)).1 hS).1
  have hdG0 : ∀ t ∈ Icc (-1 : ℝ) 1,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (γA t)
        (mfderiv 𝓘(ℝ, ℝ) I γA t 1) = 0 := by
    intro t ht
    have hGd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (γA t) :=
      ((hGsm _ (hSOL (harcs.memA t ht).1)).contMDiffAt
        (hOL.mem_nhds (hSOL (harcs.memA t ht).1))).mdifferentiableAt (by simp)
    have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γA t :=
      (harcs.smoothA t).mdifferentiableAt (by simp)
    have hev : (D.leftCoord q hq ε ∘ γA) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (show -1 - δ < t by linarith [ht.1])
        (show t < 1 + δ by linarith [ht.2])] with s hs
      exact hG0 s hs
    have h1 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ))
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))))
      (0 : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) t).congr_of_eventuallyEq hev
    have h2 := hGd.hasMFDerivAt.comp t hγd.hasMFDerivAt
    have h3 := h2.mfderiv.symm.trans h1.mfderiv
    have h4 := congrArg (fun L => L 1) h3
    simpa using h4
  have hind : ∀ t ∈ Icc (-1 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I γA t 1 : TangentSpace I (γA t)), X.Y (γA t)] := by
    intro t ht
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have h1 := congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
      (D.leftCoord q hq ε) (γA t)) hsu
    rw [map_add, map_smul, map_smul, hdG0 t ht, smul_zero, zero_add, map_zero] at h1
    have hu : u = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (htr t ht)
    rw [hu, zero_smul, add_zero] at hsu
    refine ⟨?_, hu⟩
    rcases smul_eq_zero.1 hsu with h | h
    · exact h
    · exact absurd h (harcs.immA t ht)
  obtain ⟨r₀, ρ₀, hr₀, hr₀ρ₀, hρ₀, σ, τ, hσs, hτs, hτ0, hσline, hbd, hinjστ, himmστ, hcornL,
    hcornR⟩ := exists_diameterReparam
  set Sg : Set (Fin 2 → ℝ) := {y | |y 0| < 1 + r₀ ∧ |y 1| < r₀} with hSgdef
  have hSgo : IsOpen Sg :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  obtain ⟨hψsm, hder, η, hη, hII⟩ := exists_reparamFlowStrip X harcs.smoothA
    (by norm_num : (-1 : ℝ) ≤ 1) harcs.injA hind hSgo hσs hτs hinjστ
    (fun y hy => himmστ y hy.1 hy.2)
  have hpi : ∀ (u w : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ), DifferentiableAt ℝ u y →
      DifferentiableAt ℝ w y → ∀ v, fderiv ℝ (fun y' => ![u y', w y']) y v =
        ![fderiv ℝ u y v, fderiv ℝ w y v] := by
    intro u w y hu hw v
    have h : HasFDerivAt (fun y' => ![u y', w y'])
        (ContinuousLinearMap.pi (fun i => ![fderiv ℝ u y, fderiv ℝ w y] i)) y := by
      rw [hasFDerivAt_pi']
      intro i
      fin_cases i
      · simpa using hu.hasFDerivAt
      · simpa using hw.hasFDerivAt
    rw [h.fderiv]
    ext i
    fin_cases i <;> simp
  have hτd : ∀ y ∈ Sg, y 1 = 0 → fderiv ℝ τ y (Pi.single 1 1) ≠ 0 := by
    intro y hy hy1
    have hσd : DifferentiableAt ℝ σ y :=
      (hσs.contDiffAt (hSgo.mem_nhds hy)).differentiableAt (by simp)
    have hτdd : DifferentiableAt ℝ τ y :=
      (hτs.contDiffAt (hSgo.mem_nhds hy)).differentiableAt (by simp)
    have hline : ∀ s : ℝ, y + s • Pi.single 0 1 = ![y 0 + s, 0] := by
      intro s
      ext i
      fin_cases i <;> simp [hy1]
    have hlin : HasDerivAt (fun s : ℝ => y + s • (Pi.single 0 1 : Fin 2 → ℝ))
        (Pi.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin 2 → ℝ)).const_add y
    have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), |y 0 + s| < 1 + r₀ := by
      have hc : Continuous fun s : ℝ => |y 0 + s| := by fun_prop
      have h0 : |y 0 + 0| < 1 + r₀ := by simpa using hy.1
      exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds h0)
    have hτline : fderiv ℝ τ y (Pi.single 0 1) = 0 := by
      have hτ' : HasFDerivAt τ (fderiv ℝ τ y) (y + (0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
        simpa using hτdd.hasFDerivAt
      have h1 := hτ'.comp_hasDerivAt (0 : ℝ) hlin
      have h2 : HasDerivAt (τ ∘ fun s : ℝ => y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hnear] with s hs
        change τ (y + s • Pi.single 0 1) = 0
        rw [hline s]
        exact (hτ0 _ (by simpa using hs) (by simpa using hr₀)).2 (by simp)
      exact h1.unique h2
    have hσline' : fderiv ℝ σ y (Pi.single 0 1) = 1 := by
      have hσ' : HasFDerivAt σ (fderiv ℝ σ y) (y + (0 : ℝ) • (Pi.single 0 1 : Fin 2 → ℝ)) := by
        simpa using hσd.hasFDerivAt
      have h1 := hσ'.comp_hasDerivAt (0 : ℝ) hlin
      have h2 : HasDerivAt (σ ∘ fun s : ℝ => y + s • (Pi.single 0 1 : Fin 2 → ℝ)) 1 0 := by
        have h3 : HasDerivAt (fun s : ℝ => y 0 + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (y 0)
        refine h3.congr_of_eventuallyEq ?_
        filter_upwards [hnear] with s hs
        change σ (y + s • Pi.single 0 1) = y 0 + s
        rw [hline s]
        exact hσline _ hs
      exact h1.unique h2
    intro h0
    have hv : (Pi.single 1 1 - fderiv ℝ σ y (Pi.single 1 1) • Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have := congrFun h 1
      simp at this
    apply hv
    apply himmστ y hy.1 hy.2
    rw [map_zero, hpi σ τ y hσd hτdd, map_sub, map_smul, map_sub, map_smul, hσline', h0,
      hτline]
    ext i
    fin_cases i <;> simp
  obtain ⟨hθs, hθrefl, hθpos, hθpolar, hθinj, hθd⟩ := whitneyAngle_spec
  have hK1 := LevelField.eventually_flow_eq_of_chartDir X hV₁ (hφ₁.smooth.mono hV₁U) hX₁ h0V₁
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hK1
  have hK2 := LevelField.eventually_flow_eq_of_chartDir X hV₂ (hφ₂.smooth.mono hV₂U) hX₂ h0V₂
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hK2
  obtain ⟨ρ, hρpos, hρρ₀, hρ14, hρδ, hρ1, hρ2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ ≤ 1 / 4 ∧
      ρ ≤ δ / 2 ∧ 2 * ρ * (‖a₁‖ + 1) ≤ ε₁ ∧ 2 * ρ * (‖a₂‖ + 1) ≤ ε₂ := by
    have hρ₀pos : 0 < ρ₀ := by linarith
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ε₁ / (2 * (‖a₁‖ + 1)) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ε₂ / (2 * (‖a₂‖ + 1)) := ⟨_, rfl⟩
    have hApos : 0 < A := by rw [hA]; positivity
    have hBpos : 0 < B := by rw [hB]; positivity
    have hA' : 2 * A * (‖a₁‖ + 1) = ε₁ := by
      rw [hA]; field_simp
    have hB' : 2 * B * (‖a₂‖ + 1) = ε₂ := by
      rw [hB]; field_simp
    refine ⟨min (min ρ₀ (1 / 4)) (min (δ / 2) (min A B)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hρ₀pos (by norm_num)) (lt_min (by linarith) (lt_min hApos hBpos))
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have h : min (min ρ₀ (1 / 4)) (min (δ / 2) (min A B)) ≤ A :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [← hA']
      have h2 : (0 : ℝ) ≤ ‖a₁‖ + 1 := by positivity
      have := mul_le_mul_of_nonneg_right h h2
      linarith
    · have h : min (min ρ₀ (1 / 4)) (min (δ / 2) (min A B)) ≤ B :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [← hB']
      have h2 : (0 : ℝ) ≤ ‖a₂‖ + 1 := by positivity
      have := mul_le_mul_of_nonneg_right h h2
      linarith
  have hdist : ∀ (y : Fin 2 → ℝ) (x0 : ℝ), dist y ![x0, 0] < ρ → |y 0 - x0| < ρ ∧ |y 1| < ρ := by
    intro y x0 h
    rw [dist_pi_lt_iff hρpos] at h
    have h0 := h 0
    have h1 := h 1
    simp only [Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at h0 h1
    exact ⟨h0, h1⟩
  have hcor₁ : ∀ y ∈ Sg, dist y ![-1, 0] < ρ →
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁ ∈ V₁ ∧
      X.flow (τ y) (γA (σ y)) =
        φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁) := by
    intro y hy hd
    obtain ⟨hd0, hd1⟩ := hdist y (-1) hd
    have hy0 : y 0 < -1 + ρ₀ := by have := (abs_lt.1 hd0).2; linarith
    obtain ⟨hσy, hτy⟩ := hcornL y hy.1 hy.2 hy0
    obtain ⟨hbd1, hbd2⟩ := hbd y hy.1 hy.2
    have hs1 : |σ y + 1| < 2 * ρ := by
      calc |σ y + 1| = |(σ y - y 0) + (y 0 - -1)| := by ring_nf
        _ ≤ |σ y - y 0| + |y 0 - -1| := abs_add_le _ _
        _ < 2 * ρ := by linarith
    have ht2 : |τ y| < 2 * ρ := by linarith
    obtain ⟨-, hγ⟩ := harcs.endA₁ (σ y) (by linarith)
    have hna : ‖(σ y + 1) • a₁‖ < ε₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right hs1.le (norm_nonneg a₁)
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₁‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₁]) (by linarith)
      linarith
    have hnt : |τ y| < ε₁ := by
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₁‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₁]) (by linarith)
      linarith
    have hP := hb₁ (y := ((σ y + 1) • a₁, τ y)) (by
      rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero]
      exact max_lt hna hnt)
    have e1 : 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = σ y + 1 := by rw [hσy]; ring
    rw [e1, ← hτy]
    exact ⟨hP.1, by rw [hγ]; exact hP.2⟩
  have hcor₂ : ∀ y ∈ Sg, dist y ![1, 0] < ρ →
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂ ∈ V₂ ∧
      X.flow (τ y) (γA (σ y)) =
        φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂) := by
    intro y hy hd
    obtain ⟨hd0, hd1⟩ := hdist y 1 hd
    have hy0 : 1 - ρ₀ < y 0 := by have := (abs_lt.1 hd0).1; linarith
    obtain ⟨hσy, hτy⟩ := hcornR y hy.1 hy.2 hy0
    obtain ⟨hbd1, hbd2⟩ := hbd y hy.1 hy.2
    have hs1 : |σ y - 1| < 2 * ρ := by
      calc |σ y - 1| = |(σ y - y 0) + (y 0 - 1)| := by ring_nf
        _ ≤ |σ y - y 0| + |y 0 - 1| := abs_add_le _ _
        _ < 2 * ρ := by linarith
    have hs1' : |1 - σ y| < 2 * ρ := by rw [abs_sub_comm]; exact hs1
    have ht2 : |τ y| < 2 * ρ := by linarith
    obtain ⟨-, hγ⟩ := harcs.endA₂ (σ y) (by linarith)
    have hna : ‖(1 - σ y) • a₂‖ < ε₂ := by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right hs1'.le (norm_nonneg a₂)
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₂‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₂]) (by linarith)
      linarith
    have hnt : |τ y| < ε₂ := by
      have h3 : 2 * ρ * 1 ≤ 2 * ρ * (‖a₂‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg a₂]) (by linarith)
      linarith
    have hP := hb₂ (y := ((1 - σ y) • a₂, τ y)) (by
      rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero]
      exact max_lt hna hnt)
    have e1 : 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 1 - σ y := by rw [hσy]
    rw [e1, ← hτy]
    exact ⟨hP.1, by rw [hγ]; exact hP.2⟩
  obtain ⟨rm, hrm, hmid⟩ := diameterStrip_middle hf D hp hq hv hc₁ hc₂ harcs.smoothA harcs.memA X
    htr hSgo hψsm (fun y hy => hτ0 y hy.1 hy.2) (fun y hy => hbd y hy.1 hy.2) hτd hder
    (half_pos hρpos)
  obtain ⟨r, hr, hrr₀, hrη, hrm', hrρ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ η / 2 ∧ r ≤ rm ∧
      r ≤ ρ / 2 :=
    ⟨min (min r₀ (η / 2)) (min rm (ρ / 2)),
      lt_min (lt_min hr₀ (by linarith)) (lt_min hrm (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set N : Set (Fin 2 → ℝ) := {y | |y 0| < 1 + r ∧ |y 1| < r} with hNdef
  have hNo : IsOpen N :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  have hNSg : N ⊆ Sg := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hNII : N ⊆ Sg ∩ {y | σ y ∈ Ioo (-1 - η) (1 + η) ∧ τ y ∈ Ioo (-η) η} := by
    intro y hy
    obtain ⟨hb1, hb2⟩ := hbd y (hNSg hy).1 (hNSg hy).2
    have h1 := abs_lt.1 hy.1
    have h2 := hy.2
    have h3 := abs_le.1 hb1
    have h4 := abs_le.1 hb2
    refine ⟨hNSg hy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hflow0 : ∀ x : M, X.flow 0 x = x := fun x =>
    DifferentialGeometry.Analysis.ODE.curveAt_zero _ _ x
  have hx₁ : X.flow (τ ![-1, 0]) (γA (σ ![-1, 0])) = x₁ := by
    have h1 : σ ![-1, 0] = -1 := hσline (-1) (by rw [abs_neg, abs_one]; linarith)
    have h2 : τ ![-1, 0] = 0 :=
      (hτ0 ![-1, 0] (by simp [hr₀]) (by simpa using hr₀)).2 (by simp)
    rw [h1, h2, hflow0, (harcs.endA₁ (-1) (by simpa using hδ)).2]
    simp [hφ₁.center]
  have hx₂ : X.flow (τ ![1, 0]) (γA (σ ![1, 0])) = x₂ := by
    have h1 : σ ![1, 0] = 1 := hσline 1 (by rw [abs_one]; linarith)
    have h2 : τ ![1, 0] = 0 :=
      (hτ0 ![1, 0] (by simp [hr₀]) (by simpa using hr₀)).2 (by simp)
    rw [h1, h2, hflow0, (harcs.endA₂ 1 (by simpa using hδ)).2]
    simp [hφ₂.center]
  set P : Set (Fin 2 → ℝ) := {y | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} with hPdef
  have hPo : IsOpen P := isOpen_lt continuous_const (by fun_prop)
  have hposP : ∀ z : Fin 2 → ℝ, z 0 ≠ 0 → z ∈ P := by
    intro z hz
    have hz2 : 0 < z 0 ^ 2 := by positivity
    have h1 : |z 1| < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) :=
      (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)
    change 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) + z 1
    linarith [neg_abs_le (z 1)]
  have hθdiff : ∀ z ∈ P, DifferentiableAt ℝ whitneyAngle z := fun z hz =>
    (hθs.contDiffAt (hPo.mem_nhds hz)).differentiableAt (by simp)
  have hsdiff : ∀ z : Fin 2 → ℝ, z 0 ≠ 0 →
      DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) z := by
    intro z hz
    have hz2 : 0 < z 0 ^ 2 := by positivity
    exact DifferentiableAt.sqrt (by fun_prop) (by positivity)
  have hcollar : D.IsWhitneyCollar c hp hq ε x₁ x₂ N (fun y => X.flow (τ y) (γA (σ y))) := by
    refine isWhitneyCollar_of_local D hp hq hNo (hII.2.mono hNII) hx₁ hx₂ ?_
    intro y hy
    by_cases h1 : dist y ![-1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![-1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, h1⟩, ?_⟩
      have hz : ∀ z ∈ N ∩ Metric.ball ![-1, 0] ρ, z 0 < 0 ∧ z ∈ P ∧ z ∈ Sg ∧
          dist z ![-1, 0] < ρ ∧ z 0 < -1 + ρ₀ := by
        intro z hz
        obtain ⟨hd0, hd1⟩ := hdist z (-1) hz.2
        have := (abs_lt.1 hd0).2
        have hz0 : z 0 < 0 := by linarith
        exact ⟨hz0, hposP z hz0.ne, hNSg hz.1, hz.2, by linarith⟩
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₁ harcs.dirA.1 harcs.dirA.2.2.1
        harcs.dirB.1 harcs.dirB.2.2.1 (hNo.inter Metric.isOpen_ball) ?_
        (α := fun y => Real.pi - whitneyAngle y) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx₁ hx₂
      · intro z hz' h0
        have := (hz z hz').1
        rw [h0] at this
        simp at this
      · exact contDiffOn_const.sub (hθs.mono fun z hz' => (hz z hz').2.1)
      · intro z hz'
        obtain ⟨-, -, hzS, -, hz0⟩ := hz z hz'
        rw [← (hcornL z hzS.1 hzS.2 hz0).2]
        exact hτ0 z hzS.1 hzS.2
      · intro z hz' _
        obtain ⟨hz0, hzP, -, -, -⟩ := hz z hz'
        rw [fderiv_const_sub, neg_apply, (hθd z hzP).2.2, neg_ne_zero]
        have : 0 < z 0 ^ 2 := by have := hz0.ne; positivity
        have h2 : (0 : ℝ) < z 0 ^ 2 + z 1 ^ 2 := by linarith [sq_nonneg (z 1)]
        exact div_ne_zero hz0.ne h2.ne'
      · intro z hz' z' hz'' heq
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        apply hθinj (hz z hz').2.1 (hz z' hz'').2.1
        simp only
        rw [show whitneyAngle z = whitneyAngle z' by linarith, h1]
      · intro z hz'
        obtain ⟨hz0, hzP, -, -, -⟩ := hz z hz'
        have hd1 : DifferentiableAt ℝ (fun y => Real.pi - whitneyAngle y) z :=
          (differentiableAt_const _).sub (hθdiff z hzP)
        rw [injective_iff_map_eq_zero]
        intro v hv
        rw [hpi _ _ z hd1 (hsdiff z hz0.ne)] at hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
        rw [fderiv_const_sub, neg_apply, neg_eq_zero] at h0
        apply (injective_iff_map_eq_zero _).1 (hθd z hzP).1 v
        rw [hpi _ _ z (hθdiff z hzP) (hsdiff z hz0.ne)]
        ext i
        fin_cases i <;> simp [h0, h1]
      · intro z hz'
        exact hV₁U (hcor₁ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).1
      · intro z hz'
        exact (hcor₁ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).2
    by_cases h2 : dist y ![1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, h2⟩, ?_⟩
      have hz : ∀ z ∈ N ∩ Metric.ball ![1, 0] ρ, 0 < z 0 ∧ z ∈ P ∧ z ∈ Sg ∧
          dist z ![1, 0] < ρ ∧ 1 - ρ₀ < z 0 := by
        intro z hz
        obtain ⟨hd0, hd1⟩ := hdist z 1 hz.2
        have := (abs_lt.1 hd0).1
        have hz0 : 0 < z 0 := by linarith
        exact ⟨hz0, hposP z hz0.ne', hNSg hz.1, hz.2, by linarith⟩
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₂ harcs.dirA.2.1
        harcs.dirA.2.2.2 harcs.dirB.2.1 harcs.dirB.2.2.2 (hNo.inter Metric.isOpen_ball) ?_
        (α := whitneyAngle) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx₁ hx₂
      · intro z hz' h0
        have := (hz z hz').1
        rw [h0] at this
        simp at this
      · exact hθs.mono fun z hz' => (hz z hz').2.1
      · intro z hz'
        obtain ⟨-, -, hzS, -, hz0⟩ := hz z hz'
        rw [← (hcornR z hzS.1 hzS.2 hz0).2]
        exact hτ0 z hzS.1 hzS.2
      · intro z hz' _
        obtain ⟨hz0, hzP, -, -, -⟩ := hz z hz'
        rw [(hθd z hzP).2.2]
        have : 0 < z 0 ^ 2 := by positivity
        exact div_ne_zero hz0.ne' (by positivity)
      · exact hθinj.mono fun z hz' => (hz z hz').2.1
      · intro z hz'
        exact (hθd z (hz z hz').2.1).1
      · intro z hz'
        exact hV₂U (hcor₂ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).1
      · intro z hz'
        exact (hcor₂ z (hz z hz').2.2.1 (hz z hz').2.2.2.1).2
    · have hfar : ∀ z ∈ N, ¬ dist z ![-1, 0] < ρ → ¬ dist z ![1, 0] < ρ → |z 0| ≤ 1 - ρ := by
        intro z hz hn1 hn2
        have hz1 : |z 1| < ρ := by linarith [hz.2]
        have hc1 : ρ ≤ |z 0 - -1| := by
          by_contra hc
          apply hn1
          rw [dist_pi_lt_iff hρpos]
          intro b
          fin_cases b
          · simpa [Real.dist_eq] using (not_le.1 hc)
          · simpa [Real.dist_eq] using hz1
        have hc2 : ρ ≤ |z 0 - 1| := by
          by_contra hc
          apply hn2
          rw [dist_pi_lt_iff hρpos]
          intro b
          fin_cases b
          · simpa [Real.dist_eq] using (not_le.1 hc)
          · simpa [Real.dist_eq] using hz1
        have hz0 := abs_lt.1 hz.1
        rw [abs_le]
        rcases le_abs'.1 hc1 with h | h <;> rcases le_abs'.1 hc2 with h' | h' <;>
          constructor <;> linarith
      have hyf := hfar y hy h1 h2
      refine ⟨N ∩ {z | |z 0| < 1 - ρ / 2}, inter_subset_left,
        hNo.inter (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const),
        ⟨hy, by change |y 0| < 1 - ρ / 2; linarith⟩, ?_⟩
      have hM : ∀ z ∈ N ∩ {z | |z 0| < 1 - ρ / 2}, _ := fun z hz =>
        hmid z (hNSg hz.1) (le_of_lt hz.2) (lt_of_lt_of_le hz.1.2 hrm')
      exact
        { isOpen_N := hNo.inter (isOpen_lt (continuous_abs.comp (continuous_apply 0))
            continuous_const)
          smooth := hψsm.mono fun z hz => hNSg hz.1
          immersion := fun z hz => hII.1 z (hNII hz.1)
          inj := hII.2.mono fun z hz => hNII hz.1
          level := by
            intro z hz
            rw [LevelField.comp_flow hf X]
            obtain ⟨hb1, -⟩ := hbd z (hNSg hz.1).1 (hNSg hz.1).2
            have h3 := abs_le.1 hb1
            have h4 := abs_lt.1 (show |z 0| < 1 - ρ / 2 from hz.2)
            have h5 := hz.1.2
            have hσI : σ z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
            exact hlevS (harcs.memA (σ z) hσI).1
          memA := fun z hz => (hM z hz).1
          memB := fun z hz => ⟨fun h => absurd h (hM z hz).2.1, fun h => absurd h (hM z hz).2.2.1⟩
          transA := fun z hz => (hM z hz).2.2.2
          transB := fun z hz h => absurd h (hM z hz).2.2.1
          corner₁ := hx₁
          corner₂ := hx₂ }
  refine ⟨ρ, r / 2, hρpos, half_pos hr, N, fun y => X.flow (τ y) (γA (σ y)), ?_, hcollar, ?_, ?_,
    ?_⟩
  · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    have hy0 : y 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (y 1)]
    have hy0' : |y 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hy0
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg hy2]
    linarith
  · exact fun y hy hd => (hcor₁ y (hNSg hy) hd).2
  · exact fun y hy hd => (hcor₂ y (hNSg hy) hd).2
  · intro O hO κ hκ hγO
    obtain ⟨ηO, hηO, hflowO⟩ :=
      LevelField.exists_flow_mem X harcs.smoothA.continuous isCompact_Icc hO hγO
    refine ⟨ηO / 2, half_pos hηO, fun y hy hy1 hy0 => ?_⟩
    obtain ⟨hb1, hb2⟩ := hbd y (hNSg hy).1 (hNSg hy).2
    have h0 := abs_le.1 hy0
    exact hflowO (σ y) (y 0) ⟨by linarith, by linarith⟩ (by linarith) (τ y) (by linarith)

theorem exists_circleStrip (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ)
    (X' : LevelField I f) {V₁ V₂ : Set (Fin (n - 1) → ℝ)} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (h0V₁ : (0 : Fin (n - 1) → ℝ) ∈ V₁) (h0V₂ : (0 : Fin (n - 1) → ℝ) ∈ V₂) (hV₁U : V₁ ⊆ U₁)
    (hV₂U : V₂ ⊆ U₂)
    (hX₁ : ∀ z ∈ V₁, X'.Y (φ₁ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₁ z a₁)
    (hX₂ : ∀ z ∈ V₂, X'.Y (φ₂ z) = mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ₂ z a₂)
    (htr : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (γB t)
        (X'.Y (γB t)) ≠ 0) :
    ∃ ρ r₂ : ℝ, 0 < ρ ∧ 0 < r₂ ∧ r₂ ≤ 1 ∧ ∃ (N : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M),
      {y | y ∈ whitneyHalf ∧ (1 - r₂) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2} ⊆ N ∧
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ ∧
      (∀ y ∈ N, dist y ![-1, 0] < ρ →
        ψ y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁)) ∧
      (∀ y ∈ N, dist y ![1, 0] < ρ →
        ψ y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂)) ∧
      ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc κ (Real.pi - κ), γB t ∈ O) →
        ∃ r' > 0, ∀ y ∈ N, |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r' → 2 * κ ≤ whitneyAngle y →
          whitneyAngle y ≤ Real.pi - 2 * κ → ψ y ∈ O := by
  have _ := h6
  have _ := hℓ
  have _ := hℓn
  classical
  obtain ⟨hθsm, hθrefl, hθpos, hθpolar, hθinj, hθd⟩ := whitneyAngle_spec
  have hδ := harcs.hδ
  have hΩo : IsOpen {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hΩne : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      y 0 ^ 2 + y 1 ^ 2 ≠ 0 := by
    intro y hy h
    have h1 : y 1 = 0 := by
      have h2 : y 1 ^ 2 = 0 :=
        le_antisymm (by linarith only [h, sq_nonneg (y 0)]) (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).1 h2
    rw [h, Real.sqrt_zero, h1] at hy
    simp at hy
  have hθcont : ContinuousOn whitneyAngle
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := hθsm.continuousOn
  have hθdiff : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ whitneyAngle y := fun y hy =>
    (hθsm.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by simp)
  have hRdiff : ∀ y : Fin 2 → ℝ, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 →
      DifferentiableAt ℝ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y := fun y hy =>
    (by fun_prop : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) y).sqrt
      (hΩne y hy)
  have hRsm : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := fun y hy =>
    ((by fun_prop : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) y).sqrt
      (hΩne y hy)).contDiffWithinAt
  have hvec : ∀ (g h : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ), DifferentiableAt ℝ g y →
      DifferentiableAt ℝ h y → ∀ v : Fin 2 → ℝ,
      fderiv ℝ (fun x => ![g x, h x]) y v = ![fderiv ℝ g y v, fderiv ℝ h y v] := by
    intro g h y hg hh v
    have hd : DifferentiableAt ℝ (fun x => ![g x, h x]) y := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · simpa using hg
      · simpa using hh
    have key : ∀ i, fderiv ℝ (fun x => ![g x, h x]) y v i =
        fderiv ℝ (fun x => ![g x, h x] i) y v := by
      intro i
      rw [((hasFDerivAt_pi'.1 hd.hasFDerivAt) i).fderiv]
      rfl
    ext i
    rw [key i]
    fin_cases i <;> simp
  have hcoordN_smul : ∀ (s : ℝ) (v : Fin (n - 1) → ℝ) (j : ℕ),
      coordN (s • v) j = s * coordN v j := by
    intro s v j
    unfold coordN
    split_ifs <;> simp
  have hpstrip : f p ∈ Ioo a b := D.inStrip p hp (D.chart p hp).p_mem_image_ball
  have hqstrip : f q ∈ Ioo a b := D.inStrip q hq (D.chart q hq).p_mem_image_ball
  have hv' := hv
  obtain ⟨hε, -, -, hrmp, -, -, hunit⟩ := hv'
  have hU' : ∀ y, f y ∈ Icc (f p + ε) c → ∀ x hx, y ∉ D.smallBall x hx :=
    fun y hy x hx => hunit y ⟨hy.1, by linarith only [hy.2, hc₂]⟩ x hx
  have hεR : 2 * ε ≤ (D.chart p hp).R ^ 2 := by
    have h2 : D.rm p hp ^ 2 ≤ (D.chart p hp).R ^ 2 :=
      pow_le_pow_left₀ (D.rm_pos p hp).le (D.hrm p hp).2 2
    linarith only [hrmp, h2, hε]
  have hSRlev : D.rightSphere p hp ε c ⊆ f ⁻¹' {c} := by
    refine D.rightSphere_subset_level hf p hp hεR
      ⟨by linarith only [hpstrip.1, hc₁, hε], by linarith only [hqstrip.2, hc₂, hε]⟩ ?_
    intro y hy
    rw [uIcc_of_le (by linarith only [hc₁])] at hy
    exact hunit y ⟨hy.1, by linarith only [hy.2, hc₂]⟩
  have hSR : ∀ s ∈ Ioo (-δ) (Real.pi + δ), γB s ∈ D.rightSphere p hp ε c := by
    intro s hs
    by_cases h0 : s < 0
    · obtain ⟨hmem, heq⟩ := harcs.endB₂ s (by rw [abs_lt]; constructor <;> linarith only [hs.1, h0, hδ])
      rw [heq, hφ₂.memR _ hmem]
      intro j hj
      rw [hcoordN_smul, harcs.dirB.2.2.2 j hj, mul_zero]
    by_cases hπ : Real.pi < s
    · obtain ⟨hmem, heq⟩ := harcs.endB₁ s (by rw [abs_lt]; constructor <;> linarith only [hs.2, hπ, hδ])
      rw [heq, hφ₁.memR _ hmem]
      intro j hj
      rw [hcoordN_smul, harcs.dirB.2.2.1 j hj, mul_zero]
    exact (harcs.memB s ⟨not_lt.1 h0, not_lt.1 hπ⟩).1
  have hlevB : ∀ s ∈ Ioo (-δ) (Real.pi + δ), f (γB s) = c := fun s hs => hSRlev (hSR s hs)
  obtain ⟨O, hOo, hSRO, hOsm, -⟩ := rightCoord_submersion hf D hp hε (by linarith only [hrmp, hε]) hc₁.le
    (by linarith only [hqstrip.2, hc₂, hε]) hU'
  have hind : ∀ t ∈ Icc (0 : ℝ) Real.pi, LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) I γB t 1 : TangentSpace I (γB t)), X'.Y (γB t)] := by
    intro t ht
    have htI : t ∈ Ioo (-δ) (Real.pi + δ) := ⟨by linarith only [ht.1, hδ], by linarith only [ht.2, hδ]⟩
    have hev : (D.rightCoord p hp ε ∘ γB) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
      exact ((mem_rightSphere_iff_coord hf D hp hε (by linarith only [hrmp, hε]) hc₁.le (by linarith only [hqstrip.2, hc₂, hε])
        hU' (hlevB s hs)).1 (hSR s hs)).1
    have hd0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε ∘ γB) t = 0 := by
      rw [mfderiv_eq_fderiv, hev.fderiv_eq]
      exact fderiv_const_apply _
    have hmdR : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (γB t) :=
      (hOsm.contMDiffAt (hOo.mem_nhds (hSRO (hSR t htI)))).mdifferentiableAt (by simp)
    have hmdγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γB t :=
      (harcs.smoothB t).mdifferentiableAt (by simp)
    rw [mfderiv_comp t hmdR hmdγ] at hd0
    have hG0 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε)
        (γB t) (mfderiv 𝓘(ℝ, ℝ) I γB t 1) = 0 := by
      have := congrArg (fun L => L 1) hd0
      simpa using this
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have h1 := congrArg (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D.rightCoord p hp ε) (γB t)) hsu
    rw [map_add, map_smul, map_smul, hG0, smul_zero, zero_add, map_zero] at h1
    have hu : u = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (htr t ht)
    refine ⟨?_, hu⟩
    rw [hu, zero_smul, add_zero] at hsu
    rcases smul_eq_zero.1 hsu with h | h
    · exact h
    · exact absurd h (harcs.immB t ht)
  have hτsm : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := contDiffOn_const.sub hRsm
  have hστ : InjOn (fun y : Fin 2 → ℝ => ![whitneyAngle y, 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)])
      {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := by
    intro y hy y' hy' hyy
    have h0 : whitneyAngle y = whitneyAngle y' := by simpa using congrFun hyy 0
    have h1 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) := by
      have := congrFun hyy 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith only [this]
    apply hθinj hy hy'
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hστd : ∀ y ∈ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1},
      Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ =>
        ![whitneyAngle y', 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y) := by
    intro y hy
    have hd1 : DifferentiableAt ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y :=
      (hRdiff y hy).const_sub 1
    rw [injective_iff_map_eq_zero]
    intro v hv0
    rw [hvec _ _ y (hθdiff y hy) hd1 v] at hv0
    have e0 : fderiv ℝ whitneyAngle y v = 0 := by simpa using congrFun hv0 0
    have e1 : fderiv ℝ (fun y' : Fin 2 → ℝ => 1 - Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y v = 0 := by
      simpa using congrFun hv0 1
    rw [fderiv_const_sub] at e1
    have e1' : fderiv ℝ (fun y' : Fin 2 → ℝ => Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) y v = 0 := by
      simpa using e1
    apply (hθd y hy).1
    rw [hvec _ _ y (hθdiff y hy) (hRdiff y hy) v, map_zero, e0, e1']
    ext i
    fin_cases i <;> simp
  obtain ⟨hψsm, hψder, η, hη, hψII⟩ := exists_reparamFlowStrip X' harcs.smoothB Real.pi_pos.le
    harcs.injB hind hΩo hθsm hτsm hστ hστd
  have hΩ1 : (![-1, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := by
    simp
  have hΩ2 : (![1, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} := by
    simp
  have hval1 : whitneyAngle ![-1, 0] = Real.pi := by
    simp [whitneyAngle, Real.arctan_neg, Real.arctan_one]
    ring
  have hval2 : whitneyAngle ![1, 0] = 0 := by
    simp [whitneyAngle, Real.arctan_one]
    ring
  have hRcont : Continuous (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) := by fun_prop
  have hK1 := LevelField.eventually_flow_eq_of_chartDir X' hV₁ (hφ₁.smooth.mono hV₁U) hX₁ h0V₁
  have hK2 := LevelField.eventually_flow_eq_of_chartDir X' hV₂ (hφ₂.smooth.mono hV₂U) hX₂ h0V₂
  have hg1 : Tendsto (fun y : Fin 2 → ℝ => ((Real.pi - whitneyAngle y) • b₁,
      1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) (𝓝 ![-1, 0]) (𝓝 ((0 : Fin (n - 1) → ℝ), (0 : ℝ))) := by
    have hc : ContinuousAt (fun y : Fin 2 → ℝ => ((Real.pi - whitneyAngle y) • b₁,
        1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) ![-1, 0] :=
      ((continuousAt_const.sub (hθcont.continuousAt (hΩo.mem_nhds hΩ1))).smul
        continuousAt_const).prodMk (continuousAt_const.sub hRcont.continuousAt)
    convert hc.tendsto using 2
    simp [hval1]
  have hg2 : Tendsto (fun y : Fin 2 → ℝ => (whitneyAngle y • b₂,
      1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) (𝓝 ![1, 0]) (𝓝 ((0 : Fin (n - 1) → ℝ), (0 : ℝ))) := by
    have hc : ContinuousAt (fun y : Fin 2 → ℝ => (whitneyAngle y • b₂,
        1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))) ![1, 0] :=
      ((hθcont.continuousAt (hΩo.mem_nhds hΩ2)).smul
        continuousAt_const).prodMk (continuousAt_const.sub hRcont.continuousAt)
    convert hc.tendsto using 2
    simp [hval2]
  have hE1 : ∀ᶠ y in 𝓝 (![-1, 0] : Fin 2 → ℝ),
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁ ∈ V₁ ∧
      X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) =
        φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁) := by
    have hθπ : ∀ᶠ y in 𝓝 (![-1, 0] : Fin 2 → ℝ), whitneyAngle y ∈ Metric.ball Real.pi δ := by
      have := (hθcont.continuousAt (hΩo.mem_nhds hΩ1)).eventually_mem
        (Metric.ball_mem_nhds (whitneyAngle ![-1, 0]) hδ)
      rwa [hval1] at this
    filter_upwards [hg1.eventually hK1, hθπ] with y h1 h2
    rw [Metric.mem_ball, Real.dist_eq] at h2
    obtain ⟨-, heq⟩ := harcs.endB₁ (whitneyAngle y) h2
    refine ⟨by rw [add_comm]; exact h1.1, ?_⟩
    rw [heq, h1.2, add_comm]
  have hE2 : ∀ᶠ y in 𝓝 (![1, 0] : Fin 2 → ℝ),
      (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂ ∈ V₂ ∧
      X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y)) =
        φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂) := by
    have hθ0 : ∀ᶠ y in 𝓝 (![1, 0] : Fin 2 → ℝ), whitneyAngle y ∈ Metric.ball 0 δ := by
      have := (hθcont.continuousAt (hΩo.mem_nhds hΩ2)).eventually_mem
        (Metric.ball_mem_nhds (whitneyAngle ![1, 0]) hδ)
      rwa [hval2] at this
    filter_upwards [hg2.eventually hK2, hθ0] with y h1 h2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h2
    obtain ⟨-, heq⟩ := harcs.endB₂ (whitneyAngle y) h2
    refine ⟨by rw [add_comm]; exact h1.1, ?_⟩
    rw [heq, h1.2, add_comm]
  obtain ⟨ρ₁, hρ₁, hρ₁'⟩ := Metric.eventually_nhds_iff.1 hE1
  obtain ⟨ρ₂, hρ₂, hρ₂'⟩ := Metric.eventually_nhds_iff.1 hE2
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min ρ₁ ρ₂) (1 / 2) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact lt_min (lt_min hρ₁ hρ₂) (by norm_num)
  have hρ1 : ρ ≤ ρ₁ := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := by rw [hρdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρh : ρ ≤ 1 / 2 := by rw [hρdef]; exact min_le_right _ _
  have hρ4 : 0 < ρ / 4 := by positivity
  obtain ⟨rm, hrm, hmid⟩ := circleStrip_middle hf D hp hq hv hc₁ hc₂ harcs.smoothB harcs.memB X'
    htr hψsm (fun y hy hR v => hψder y hy (by
      show (1 : ℝ) - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 0
      rw [hR, sub_self]) v) hρ4
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min η δ) (min rm (ρ / 4)) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact lt_min (lt_min hη hδ) (lt_min hrm hρ4)
  have hrη : r ≤ η := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrm' : r ≤ rm := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrκ : r ≤ ρ / 4 := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N, hNdef⟩ : ∃ N : Set (Fin 2 → ℝ), N =
      ({y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∩
        (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) ⁻¹' Ioo (-r) r) ∩
        whitneyAngle ⁻¹' Ioo (-r) (Real.pi + r) := ⟨_, rfl⟩
  have hNo : IsOpen N := by
    rw [hNdef]
    exact (hθcont.mono inter_subset_left).isOpen_inter_preimage
      ((continuous_const.sub hRcont).continuousOn.isOpen_inter_preimage hΩo isOpen_Ioo) isOpen_Ioo
  have hmemN : ∀ y : Fin 2 → ℝ, y ∈ N ↔ 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 ∧
      |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r ∧ -r < whitneyAngle y ∧
      whitneyAngle y < Real.pi + r := by
    intro y
    rw [hNdef, abs_lt]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo, and_assoc]
  have hNΩ : ∀ y ∈ N, 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := fun y hy => ((hmemN y).1 hy).1
  have hNII : N ⊆ {y : Fin 2 → ℝ | 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1} ∩
      {y | whitneyAngle y ∈ Ioo (0 - η) (Real.pi + η) ∧
        (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y ∈ Ioo (-η) η} := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := (hmemN y).1 hy
    rw [abs_lt] at h2
    refine ⟨h1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith only [h3, hrη]
    · linarith only [h4, hrη]
    · change -η < 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
      linarith only [h2.1, hrη]
    · change 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2) < η
      linarith only [h2.2, hrη]
  have hlevel : ∀ y ∈ N,
      f (X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) (γB (whitneyAngle y))) = c := by
    intro y hy
    obtain ⟨-, -, h3, h4⟩ := (hmemN y).1 hy
    rw [LevelField.comp_flow hf X']
    exact hlevB _ ⟨by linarith only [h3, hrδ], by linarith only [h4, hrδ]⟩
  have hx₁ : (fun y : Fin 2 → ℝ => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      (γB (whitneyAngle y))) ![-1, 0] = x₁ := by
    change X'.flow _ _ = x₁
    rw [(hρ₁' (by simpa using hρ₁)).2]
    simp [hval1, hφ₁.center]
  have hx₂ : (fun y : Fin 2 → ℝ => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
      (γB (whitneyAngle y))) ![1, 0] = x₂ := by
    change X'.flow _ _ = x₂
    rw [(hρ₂' (by simpa using hρ₂)).2]
    simp [hval2, hφ₂.center]
  have hbd : ∀ R u : ℝ, |R - 1| < ρ / 4 → |u| ≤ ρ / 4 →
      |R * Real.cos u - 1| < ρ ∧ |R * Real.sin u| < ρ := by
    intro R u hR hu
    rw [abs_lt] at hR
    have hu2 : u ^ 2 ≤ (ρ / 4) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg u) hu 2
    have hc1 := Real.one_sub_sq_div_two_le_cos (x := u)
    have hc2 := Real.cos_le_one u
    have hs := Real.abs_sin_le_abs (x := u)
    have hR0 : 0 < R := by linarith only [hR.1, hρh]
    have hR2 : R ≤ 2 := by linarith only [hR.2, hρh]
    have hRu : R * u ^ 2 ≤ 2 * (ρ / 4) ^ 2 :=
      mul_le_mul hR2 hu2 (sq_nonneg _) (by norm_num)
    have hρsq : (ρ / 4) ^ 2 ≤ ρ / 32 := by
      have h := mul_le_mul_of_nonneg_left hρh hρ.le
      have e : (ρ / 4) ^ 2 = ρ * ρ / 16 := by ring
      rw [e]
      linarith only [h]
    have hl := mul_le_mul_of_nonneg_left hc1 hR0.le
    have hu' := mul_le_mul_of_nonneg_left hc2 hR0.le
    have e3 : R * (1 - u ^ 2 / 2) = R - R * u ^ 2 / 2 := by ring
    rw [mul_one] at hu'
    constructor
    · rw [abs_lt]
      constructor
      · linarith only [hl, e3, hRu, hρsq, hR.1, hρ]
      · linarith only [hu', hR.2, hρ]
    · rw [abs_mul, abs_of_pos hR0]
      have h1 : R * |Real.sin u| ≤ R * (ρ / 4) := mul_le_mul_of_nonneg_left (hs.trans hu) hR0.le
      have h2 : R * (ρ / 4) ≤ 2 * (ρ / 4) := mul_le_mul_of_nonneg_right hR2 hρ4.le
      linarith only [h1, h2, hρ]
  refine ⟨ρ, r / 2, hρ, by positivity, by linarith only [hrκ, hρh], N, fun y => X'.flow (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
    (γB (whitneyAngle y)), ?_, ?_, fun y _ hy => (hρ₁' (lt_of_lt_of_le hy hρ1)).2,
    fun y _ hy => (hρ₂' (lt_of_lt_of_le hy hρ2)).2, ?_⟩
  · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    have hRnn := Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)
    have hRsq := Real.sq_sqrt (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1)))
    have hRle : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt hy1).trans_eq Real.sqrt_one
    have hr2 : 0 ≤ 1 - r / 2 := by linarith only [hrκ, hρh]
    have hRge : 1 - r / 2 ≤ Real.sqrt (y 0 ^ 2 + y 1 ^ 2) :=
      (Real.sqrt_sq hr2).symm.le.trans (Real.sqrt_le_sqrt hy3)
    have hRpos : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by linarith only [hRge, hrκ, hρh]
    have hΩy : 0 < Real.sqrt (y 0 ^ 2 + y 1 ^ 2) + y 1 := by linarith only [hRpos, hy2]
    obtain ⟨hθI, -, hy1p⟩ := hθpolar y hΩy
    have hθ0 : 0 ≤ whitneyAngle y := by
      by_contra h'
      have h := not_le.1 h'
      have hs := Real.sin_neg_of_neg_of_neg_pi_lt h (by linarith only [hθI.1, Real.pi_pos])
      have := mul_neg_of_pos_of_neg hRpos hs
      linarith only [this, hy1p, hy2]
    have hθπ : whitneyAngle y ≤ Real.pi := by
      by_contra h'
      have h := not_le.1 h'
      have hs : 0 < Real.sin (whitneyAngle y - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith only [h]) (by linarith only [hθI.2, Real.pi_pos])
      rw [Real.sin_sub_pi] at hs
      have := mul_neg_of_pos_of_neg hRpos (neg_pos.1 hs)
      linarith only [this, hy1p, hy2]
    rw [hmemN]
    refine ⟨hΩy, ?_, by linarith only [hθ0, hr], by linarith only [hθπ, hr]⟩
    rw [abs_lt]
    constructor <;> linarith only [hRle, hRge, hr]
  · refine isWhitneyCollar_of_local D hp hq hNo (hψII.2.mono hNII) hx₁ hx₂ ?_
    intro y hy
    obtain ⟨hΩy, hRy, hθy1, hθy2⟩ := (hmemN y).1 hy
    have hNne : ∀ z ∈ N, z ≠ 0 := by
      intro z hz h0
      have := hNΩ z hz
      rw [h0] at this
      simp at this
    by_cases hc1 : dist y ![-1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![-1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, hc1⟩, ?_⟩
      have hneg : ∀ z ∈ N ∩ Metric.ball ![-1, 0] ρ, z 0 < -1 / 2 := by
        intro z hz
        have h := (dist_le_pi_dist z ![-1, 0] 0).trans_lt hz.2
        rw [Real.dist_eq] at h
        simp only [Matrix.cons_val_zero] at h
        rw [abs_lt] at h
        linarith only [h.2, hρh]
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₁ harcs.dirA.1 harcs.dirA.2.2.1
        harcs.dirB.1 harcs.dirB.2.2.1 (hNo.inter Metric.isOpen_ball)
        (fun z hz => hNne z hz.1) (α := fun z => Real.pi - whitneyAngle z)
        (contDiffOn_const.sub (hθsm.mono fun z hz => hNΩ z hz.1)) ?_ ?_ ?_ ?_
        (fun z hz => hV₁U (hρ₁' (lt_of_lt_of_le hz.2 hρ1)).1)
        (fun z hz => (hρ₁' (lt_of_lt_of_le hz.2 hρ1)).2) hx₁ hx₂
      · intro z hz
        have hz0 := hneg z hz
        have hzΩ := hNΩ z hz.1
        constructor
        · intro h
          have hθ : whitneyAngle z = Real.pi := by linarith only [h]
          rw [(hθpolar z hzΩ).2.2, hθ, Real.sin_pi, mul_zero]
        · intro h
          have h1 := hθrefl z
          have h2 := hθpos ![-z 0, z 1] (by simp; linarith only [hz0])
          rw [h] at h1 h2
          simp at h2
          linarith only [h1, h2]
      · intro z hz h
        have hz0 := hneg z hz
        have hzΩ := hNΩ z hz.1
        rw [fderiv_const_sub]
        change -(fderiv ℝ whitneyAngle z (Pi.single 1 1)) ≠ 0
        rw [(hθd z hzΩ).2.2, h, neg_ne_zero]
        have hz0' : z 0 ≠ 0 := (show z 0 < 0 by linarith only [hz0]).ne
        rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
        exact div_ne_zero hz0' (pow_ne_zero 2 hz0')
      · intro z hz z' hz' hzz
        have h0 : Real.pi - whitneyAngle z = Real.pi - whitneyAngle z' := by
          simpa using congrFun hzz 0
        have h1 : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) = Real.sqrt (z' 0 ^ 2 + z' 1 ^ 2) := by
          have := congrFun hzz 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linarith only [this]
        apply hθinj (hNΩ z hz.1) (hNΩ z' hz'.1)
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          linarith only [h0]
        · simpa using h1
      · intro z hz
        have hzΩ := hNΩ z hz.1
        have hd0 : DifferentiableAt ℝ (fun y' : Fin 2 → ℝ => Real.pi - whitneyAngle y') z :=
          (hθdiff z hzΩ).const_sub _
        rw [injective_iff_map_eq_zero]
        intro v hv0
        rw [hvec _ _ z hd0 (hRdiff z hzΩ) v] at hv0
        have e0 : fderiv ℝ (fun y' : Fin 2 → ℝ => Real.pi - whitneyAngle y') z v = 0 := by
          simpa using congrFun hv0 0
        have e1 : fderiv ℝ (fun y' : Fin 2 → ℝ => Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)) z v = 0 := by
          simpa using congrFun hv0 1
        rw [fderiv_const_sub] at e0
        have e0' : fderiv ℝ whitneyAngle z v = 0 := by simpa using e0
        apply (hθd z hzΩ).1
        rw [hvec _ _ z (hθdiff z hzΩ) (hRdiff z hzΩ) v, map_zero, e0', e1]
        ext i
        fin_cases i <;> simp
    by_cases hc2 : dist y ![1, 0] < ρ
    · refine ⟨N ∩ Metric.ball ![1, 0] ρ, inter_subset_left, hNo.inter Metric.isOpen_ball,
        ⟨hy, hc2⟩, ?_⟩
      have hpos : ∀ z ∈ N ∩ Metric.ball ![1, 0] ρ, 1 / 2 < z 0 := by
        intro z hz
        have h := (dist_le_pi_dist z ![1, 0] 0).trans_lt hz.2
        rw [Real.dist_eq] at h
        simp only [Matrix.cons_val_zero] at h
        rw [abs_lt] at h
        linarith only [h.1, hρh]
      refine isWhitneyCollar_of_cornerFormula D hp hq hkp hkq hφ₂ harcs.dirA.2.1
        harcs.dirA.2.2.2 harcs.dirB.2.1 harcs.dirB.2.2.2 (hNo.inter Metric.isOpen_ball)
        (fun z hz => hNne z hz.1) (α := whitneyAngle)
        (hθsm.mono fun z hz => hNΩ z hz.1) ?_ ?_
        (hθinj.mono fun z hz => hNΩ z hz.1) (fun z hz => (hθd z (hNΩ z hz.1)).1)
        (fun z hz => hV₂U (hρ₂' (lt_of_lt_of_le hz.2 hρ2)).1)
        (fun z hz => (hρ₂' (lt_of_lt_of_le hz.2 hρ2)).2) hx₁ hx₂
      · intro z hz
        have hz0 := hpos z hz
        have hzΩ := hNΩ z hz.1
        constructor
        · intro h
          rw [(hθpolar z hzΩ).2.2, h, Real.sin_zero, mul_zero]
        · intro h
          rw [hθpos z (by linarith only [hz0]), h, zero_div, Real.arctan_zero]
      · intro z hz h
        have hz0 := hpos z hz
        have hzΩ := hNΩ z hz.1
        rw [(hθd z hzΩ).2.2, h]
        have hz0' : z 0 ≠ 0 := (show 0 < z 0 by linarith only [hz0]).ne'
        rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
        exact div_ne_zero hz0' (pow_ne_zero 2 hz0')
    · have hRy' : |Real.sqrt (y 0 ^ 2 + y 1 ^ 2) - 1| < ρ / 4 := by
        rw [abs_sub_comm]
        linarith only [hRy, hrκ]
      obtain ⟨-, hy0, hy1⟩ := hθpolar y hΩy
      have hlow : ρ / 4 < whitneyAngle y := by
        by_contra h'
        have h := not_lt.1 h'
        have hu : |whitneyAngle y| ≤ ρ / 4 := abs_le.2 ⟨by linarith only [hθy1, hrκ], h⟩
        obtain ⟨hb1, hb2⟩ := hbd _ _ hRy' hu
        rw [← hy0] at hb1
        rw [← hy1] at hb2
        apply hc2
        rw [dist_pi_lt_iff hρ, Fin.forall_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero]
        exact ⟨hb1, hb2⟩
      have hhigh : whitneyAngle y < Real.pi - ρ / 4 := by
        by_contra h'
        have h := not_lt.1 h'
        have hu : |Real.pi - whitneyAngle y| ≤ ρ / 4 := abs_le.2 ⟨by linarith only [hθy2, hrκ], by linarith only [h]⟩
        obtain ⟨hb1, hb2⟩ := hbd _ _ hRy' hu
        rw [Real.cos_pi_sub] at hb1
        rw [Real.sin_pi_sub, ← hy1] at hb2
        apply hc1
        rw [dist_pi_lt_iff hρ, Fin.forall_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sub_zero]
        refine ⟨?_, hb2⟩
        have e : y 0 - -1 = -(Real.sqrt (y 0 ^ 2 + y 1 ^ 2) * -Real.cos (whitneyAngle y) - 1) := by
          linear_combination hy0
        rw [e, abs_neg]
        exact hb1
      have hP3o : IsOpen (N ∩ whitneyAngle ⁻¹' Ioo (ρ / 4) (Real.pi - ρ / 4)) :=
        (hθcont.mono hNΩ).isOpen_inter_preimage hNo isOpen_Ioo
      have hm := fun z (hz : z ∈ N ∩ whitneyAngle ⁻¹' Ioo (ρ / 4) (Real.pi - ρ / 4)) =>
        hmid z (hNΩ z hz.1) (lt_of_lt_of_le ((hmemN z).1 hz.1).2.1 hrm') hz.2.1.le hz.2.2.le
      refine ⟨N ∩ whitneyAngle ⁻¹' Ioo (ρ / 4) (Real.pi - ρ / 4), inter_subset_left, hP3o,
        ⟨hy, hlow, hhigh⟩, ?_⟩
      exact ⟨hP3o, hψsm.mono fun z hz => hNΩ z hz.1, fun z hz => hψII.1 z (hNII hz.1),
        hψII.2.mono fun z hz => hNII hz.1, fun z hz => hlevel z hz.1,
        fun z hz => iff_of_false (hm z hz).2.1 (hm z hz).2.2.1, fun z hz => (hm z hz).1,
        fun z hz h => absurd h (hm z hz).2.2.1, fun z hz => (hm z hz).2.2.2, hx₁, hx₂⟩
  · intro O' hO' κ' hκ' hγO
    obtain ⟨η', hη', hη'O⟩ := LevelField.exists_flow_mem X' harcs.smoothB.continuous isCompact_Icc
      hO' hγO
    refine ⟨η', hη', fun y _ h1 h2 h3 => ?_⟩
    have hJ : whitneyAngle y ∈ Icc κ' (Real.pi - κ') := ⟨by linarith only [h2, hκ'], by linarith only [h3, hκ']⟩
    exact hη'O _ _ hJ (by rw [sub_self, abs_zero]; exact hη') _ h1

theorem glue_whitneyCollars (D : GradientLikeStrip I f a b crit) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) {ε c : ℝ} {x₁ x₂ : M} {NA NB A B K : Set (Fin 2 → ℝ)}
    {ψA ψB : (Fin 2 → ℝ) → M} (hA : D.IsWhitneyCollar c hp hq ε x₁ x₂ NA ψA)
    (hB : D.IsWhitneyCollar c hp hq ε x₁ x₂ NB ψB) (hAo : IsOpen A) (hBo : IsOpen B)
    (hANA : A ⊆ NA) (hBNB : B ⊆ NB) (hAB : EqOn ψA ψB (A ∩ B)) (hK : IsCompact K)
    (hKAB : K ⊆ A ∪ B) (hsep : ∀ y ∈ K ∩ A, ∀ y' ∈ K ∩ B, ψA y = ψB y' → y = y') :
    ∃ (N : Set (Fin 2 → ℝ)) (ψ₀ : (Fin 2 → ℝ) → M), K ⊆ N ∧
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀ := by
  classical
  obtain ⟨ψ₀, hψ₀A, hψ₀B, hψ₀n⟩ : ∃ ψ₀ : (Fin 2 → ℝ) → M, (∀ y ∈ A, ψ₀ y = ψA y) ∧
      (∀ y ∈ B, ψ₀ y = ψB y) ∧ (∀ y, y ∉ A → ψ₀ y = ψB y) := by
    refine ⟨fun y => if y ∈ A then ψA y else ψB y, fun y hy => by simp [hy], ?_,
      fun y hy => by simp [hy]⟩
    intro y hy
    by_cases hyA : y ∈ A
    · simp only [hyA, ite_true]
      exact hAB ⟨hyA, hy⟩
    · simp [hyA]
  have hloc : ∀ y ∈ A ∪ B, ∃ (N' : Set (Fin 2 → ℝ)) (ψ' : (Fin 2 → ℝ) → M),
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N' ψ' ∧ y ∈ N' ∧ ψ₀ =ᶠ[𝓝 y] ψ' ∧ ψ₀ y = ψ' y := by
    rintro y (hy | hy)
    · exact ⟨NA, ψA, hA, hANA hy, Filter.eventually_of_mem (hAo.mem_nhds hy) hψ₀A, hψ₀A y hy⟩
    · exact ⟨NB, ψB, hB, hBNB hy, Filter.eventually_of_mem (hBo.mem_nhds hy) hψ₀B, hψ₀B y hy⟩
  have hW : IsOpen (A ∪ B) := hAo.union hBo
  have hsmooth : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₀ (A ∪ B) := by
    intro y hy
    obtain ⟨N', ψ', hC, hyN, hev, -⟩ := hloc y hy
    exact ((hC.smooth.contMDiffAt (hC.isOpen_N.mem_nhds hyN)).congr_of_eventuallyEq
      hev).contMDiffWithinAt
  have hmf : ∀ y ∈ A ∪ B, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ₀ y) := by
    intro y hy
    obtain ⟨N', ψ', hC, hyN, hev, -⟩ := hloc y hy
    rw [hev.mfderiv_eq]
    exact hC.immersion y hyN
  have hinjK : InjOn ψ₀ K := by
    intro y hy y' hy' h
    by_cases hyA : y ∈ A <;> by_cases hy'A : y' ∈ A
    · rw [hψ₀A y hyA, hψ₀A y' hy'A] at h
      exact hA.inj (hANA hyA) (hANA hy'A) h
    · have hy'B : y' ∈ B := (hKAB hy').resolve_left hy'A
      rw [hψ₀A y hyA, hψ₀B y' hy'B] at h
      exact hsep y ⟨hy, hyA⟩ y' ⟨hy', hy'B⟩ h
    · have hyB : y ∈ B := (hKAB hy).resolve_left hyA
      rw [hψ₀B y hyB, hψ₀A y' hy'A] at h
      exact (hsep y' ⟨hy', hy'A⟩ y ⟨hy, hyB⟩ h.symm).symm
    · have hyB : y ∈ B := (hKAB hy).resolve_left hyA
      have hy'B : y' ∈ B := (hKAB hy').resolve_left hy'A
      rw [hψ₀B y hyB, hψ₀B y' hy'B] at h
      exact hB.inj (hBNB hyB) (hBNB hy'B) h
  obtain ⟨U, hUo, hKU, hUW, hUinj, hUimm⟩ := exists_injOn_nhds_of_immersion (I := I) hW
    (hsmooth.of_le (by norm_num)) hK hKAB (fun y hy => hmf y (hKAB hy)) hinjK
  have hcorner₁ : ψ₀ ![-1, 0] = x₁ := by
    by_cases h : (![-1, 0] : Fin 2 → ℝ) ∈ A
    · rw [hψ₀A _ h]; exact hA.corner₁
    · rw [hψ₀n _ h]; exact hB.corner₁
  have hcorner₂ : ψ₀ ![1, 0] = x₂ := by
    by_cases h : (![1, 0] : Fin 2 → ℝ) ∈ A
    · rw [hψ₀A _ h]; exact hA.corner₂
    · rw [hψ₀n _ h]; exact hB.corner₂
  refine ⟨U, ψ₀, hKU, ?_⟩
  exact
    { isOpen_N := hUo
      smooth := hsmooth.mono hUW
      immersion := hUimm
      inj := hUinj
      level := fun y hy => by
        obtain ⟨N', ψ', hC, hyN, -, he⟩ := hloc y (hUW hy)
        rw [he]; exact hC.level y hyN
      memA := fun y hy => by
        obtain ⟨N', ψ', hC, hyN, -, he⟩ := hloc y (hUW hy)
        rw [he]; exact hC.memA y hyN
      memB := fun y hy => by
        obtain ⟨N', ψ', hC, hyN, -, he⟩ := hloc y (hUW hy)
        rw [he]; exact hC.memB y hyN
      transA := fun y hy h1 => by
        obtain ⟨N', ψ', hC, hyN, hev, -⟩ := hloc y (hUW hy)
        have hev' : (fun y => D.leftCoord q hq ε (ψ₀ y)) =ᶠ[𝓝 y]
            (fun y => D.leftCoord q hq ε (ψ' y)) := hev.mono fun z hz => by simp only [hz]
        rw [hev'.fderiv_eq]; exact hC.transA y hyN h1
      transB := fun y hy h1 => by
        obtain ⟨N', ψ', hC, hyN, hev, -⟩ := hloc y (hUW hy)
        have hev' : (fun y => D.rightCoord p hp ε (ψ₀ y)) =ᶠ[𝓝 y]
            (fun y => D.rightCoord p hp ε (ψ' y)) := hev.mono fun z hz => by simp only [hz]
        rw [hev'.fderiv_eq]; exact hC.transB y hyN h1
      corner₁ := hcorner₁
      corner₂ := hcorner₂ }

theorem whitneyStrips_separated (D : GradientLikeStrip I f a b crit) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) {ℓ : ℕ} {ε c : ℝ} {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ)
    {ρ r₁ r₂ : ℝ} (hρ : 0 < ρ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    {NA NB : Set (Fin 2 → ℝ)} {ψA ψB : (Fin 2 → ℝ) → M}
    (hNA : {y | y ∈ whitneyHalf ∧ y 1 ≤ r₁} ⊆ NA) (hA : D.IsWhitneyCollar c hp hq ε x₁ x₂ NA ψA)
    (hA₁ : ∀ y ∈ NA, dist y ![-1, 0] < ρ →
      ψA y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁))
    (hA₂ : ∀ y ∈ NA, dist y ![1, 0] < ρ →
      ψA y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂))
    (hAloc : ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc (-1 + κ) (1 - κ), γA t ∈ O) →
      ∃ r' > 0, ∀ y ∈ NA, |y 1| < r' → |y 0| ≤ 1 - 2 * κ → ψA y ∈ O)
    (hNB : {y | y ∈ whitneyHalf ∧ (1 - r₂) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2} ⊆ NB)
    (hB : D.IsWhitneyCollar c hp hq ε x₁ x₂ NB ψB)
    (hB₁ : ∀ y ∈ NB, dist y ![-1, 0] < ρ →
      ψB y = φ₁ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₁ + (Real.pi - whitneyAngle y) • b₁))
    (hB₂ : ∀ y ∈ NB, dist y ![1, 0] < ρ →
      ψB y = φ₂ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a₂ + whitneyAngle y • b₂))
    (hBloc : ∀ O : Set M, IsOpen O → ∀ κ : ℝ, 0 < κ → (∀ t ∈ Icc κ (Real.pi - κ), γB t ∈ O) →
      ∃ r' > 0, ∀ y ∈ NB, |1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)| < r' → 2 * κ ≤ whitneyAngle y →
        whitneyAngle y ≤ Real.pi - 2 * κ → ψB y ∈ O) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      whitneyBand r ⊆ (NA ∩ {y | |y 1| < 2 * r}) ∪
        (NB ∩ {y | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧
          -(2 * r) < y 1}) ∧
      EqOn ψA ψB ((NA ∩ {y | |y 1| < 2 * r}) ∩
        (NB ∩ {y | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧
          -(2 * r) < y 1})) ∧
      ∀ y ∈ whitneyBand r ∩ (NA ∩ {y | |y 1| < 2 * r}),
        ∀ y' ∈ whitneyBand r ∩ (NB ∩ {y | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧
          y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧ -(2 * r) < y 1}),
          ψA y = ψB y' → y = y' := by
  have _ := hφ₁.zero_mem
  have _ := hφ₂.zero_mem
  set κ : ℝ := min (min r₁ r₂) (min ρ 1) / 4 with hκdef
  have hκ : 0 < κ := by
    have : 0 < min (min r₁ r₂) (min ρ 1) :=
      lt_min (lt_min hr₁ hr₂) (lt_min hρ one_pos)
    positivity
  have hκr₁ : 4 * κ ≤ r₁ := by
    have := min_le_left (min r₁ r₂) (min ρ 1); have := min_le_left r₁ r₂; linarith
  have hκr₂ : 4 * κ ≤ r₂ := by
    have := min_le_left (min r₁ r₂) (min ρ 1); have := min_le_right r₁ r₂; linarith
  have hκρ : 4 * κ ≤ ρ := by
    have := min_le_right (min r₁ r₂) (min ρ 1); have := min_le_left ρ 1; linarith
  have hκ1 : 4 * κ ≤ 1 := by
    have := min_le_right (min r₁ r₂) (min ρ 1); have := min_le_right ρ 1; linarith
  have hκsq : κ ^ 2 ≤ κ / 4 := by
    have := mul_le_mul_of_nonneg_left (show κ ≤ 1 / 4 by linarith) hκ.le
    rw [pow_two]; linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hγA : Continuous γA := harcs.smoothA.continuous
  have hγB : Continuous γB := harcs.smoothB.continuous
  have hdisj : Disjoint (γA '' Icc (-1 + κ) (1 - κ)) (γB '' Icc κ (Real.pi - κ)) := by
    rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have huI : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hvI : v ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hL : γB v ∈ D.leftSphere q hq ε c := hvu ▸ (harcs.memA u huI).1
    rcases ((harcs.memB v hvI).2.1 hL) with h | h
    · linarith [hv.1]
    · linarith [hv.2]
  obtain ⟨OA, OB, hOAo, hOBo, hKA, hKB, hOAB⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_Icc.image hγA) (isCompact_Icc.image hγB) hdisj
  obtain ⟨rA, hrA, hlocA⟩ := hAloc OA hOAo κ hκ (fun t ht => hKA ⟨t, ht, rfl⟩)
  obtain ⟨rB, hrB, hlocB⟩ := hBloc OB hOBo κ hκ (fun t ht => hKB ⟨t, ht, rfl⟩)
  set m : ℝ := min (min (min r₁ r₂) (min rA rB)) (min ρ 1) with hmdef
  have hm : 0 < m := lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hrA hrB)) (lt_min hρ one_pos)
  have hmr₁ : m ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmr₂ : m ≤ r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmrA : m ≤ rA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmrB : m ≤ rB := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmρ : m ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set t : ℝ := m / 8 with htdef
  have ht0 : 0 < t := by positivity
  have ht8 : 8 * t = m := by rw [htdef]; ring
  have hdist : ∀ (z : Fin 2 → ℝ) (e : ℝ), |z 0 - e| < ρ → |z 1| < ρ → dist z ![e, 0] < ρ := by
    intro z e h0 h1
    rw [dist_pi_lt_iff hρ]
    intro i
    fin_cases i
    · simpa [Real.dist_eq] using h0
    · simpa [Real.dist_eq] using h1
  have hcorner : ∀ z : Fin 2 → ℝ, z ∈ NA → z ∈ NB →
      (dist z ![-1, 0] < ρ ∨ dist z ![1, 0] < ρ) → ψA z = ψB z := by
    intro z hzA hzB h
    rcases h with h | h
    · rw [hA₁ z hzA h, hB₁ z hzB h]
    · rw [hA₂ z hzA h, hB₂ z hzB h]
  have hnear : ∀ (z : Fin 2 → ℝ) (e : ℝ), z 0 ^ 2 + z 1 ^ 2 ≤ 1 → 0 ≤ z 1 → 1 - e < |z 0| →
      e < ρ → z 1 < ρ → (dist z ![-1, 0] < ρ ∨ dist z ![1, 0] < ρ) := by
    intro z e hz1 hz0 hze heρ hz1ρ
    have hle : |z 0| ≤ 1 := (sq_le_one_iff_abs_le_one (z 0)).1 (by linarith [sq_nonneg (z 1)])
    have hz1' : |z 1| < ρ := by rw [abs_of_nonneg hz0]; exact hz1ρ
    rcases le_or_gt 0 (z 0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hze hle
      refine Or.inr (hdist z 1 ?_ hz1')
      rw [abs_lt]; constructor <;> linarith
    · rw [abs_of_neg hneg] at hze hle
      refine Or.inl (hdist z (-1) ?_ hz1')
      rw [abs_lt]; constructor <;> linarith
  refine ⟨t, ht0, by linarith, ?_, ?_, ?_⟩
  · rintro y ⟨hyH, hy⟩
    have hyH' : y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1 := hyH
    rcases hy with hy | hy
    · left
      refine ⟨hNA ⟨hyH, by linarith⟩, ?_⟩
      change |y 1| < 2 * t
      rw [abs_of_nonneg hyH'.2]
      linarith
    · right
      have h1 : (1 - r₂) ^ 2 ≤ (1 - t) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (1 - 2 * t) ^ 2 < (1 - t) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
      have h3 : (1 : ℝ) ^ 2 < (1 + 2 * t) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) zero_le_one two_ne_zero
      rw [one_pow] at h3
      exact ⟨hNB ⟨hyH, by linarith⟩, by linarith, by linarith, by linarith [hyH'.2]⟩
  · rintro y ⟨⟨hyA, hy1⟩, ⟨hyB, hs1, hs2, -⟩⟩
    have hy1' : |y 1| < 2 * t := hy1
    have hy1sq : y 1 ^ 2 < (2 * t) ^ 2 := sq_lt_sq' (abs_lt.1 hy1').1 (abs_lt.1 hy1').2
    have hs1' : (1 - 2 * t) ^ 2 < y 0 ^ 2 + y 1 ^ 2 := hs1
    have hs2' : y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * t) ^ 2 := hs2
    have hid : (1 - 2 * t) ^ 2 = 1 - 4 * t + (2 * t) ^ 2 := by ring
    have hy0sq : 1 - 4 * t < y 0 ^ 2 := by linarith
    have h4 : (1 - 4 * t) ^ 2 ≤ 1 - 4 * t := by
      have := mul_le_mul_of_nonneg_left (show 1 - 4 * t ≤ 1 by linarith)
        (show (0 : ℝ) ≤ 1 - 4 * t by linarith)
      rw [pow_two]; linarith
    have hlow : |1 - 4 * t| < |y 0| := sq_lt_sq.1 (by linarith)
    rw [abs_of_nonneg (by linarith)] at hlow
    have hup : |y 0| < 1 + 2 * t :=
      abs_lt_of_sq_lt_sq (by linarith [sq_nonneg (y 1)]) (by linarith)
    refine hcorner y hyA hyB ?_
    rcases le_or_gt 0 (y 0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hlow hup
      refine Or.inr (hdist y 1 ?_ (by linarith))
      rw [abs_lt]; constructor <;> linarith
    · rw [abs_of_neg hneg] at hlow hup
      refine Or.inl (hdist y (-1) ?_ (by linarith))
      rw [abs_lt]; constructor <;> linarith
  · rintro y ⟨hyband, hyA, hy1⟩ y' ⟨hy'band, hy'B, hs1, hs2, -⟩ heq
    have hyH : y 0 ^ 2 + y 1 ^ 2 ≤ 1 ∧ 0 ≤ y 1 := hyband.1
    have hy'H : y' 0 ^ 2 + y' 1 ^ 2 ≤ 1 ∧ 0 ≤ y' 1 := hy'band.1
    have hy1' : |y 1| < 2 * t := hy1
    have hy1lt : y 1 < 2 * t := lt_of_le_of_lt (le_abs_self _) hy1'
    have hs1' : (1 - 2 * t) ^ 2 < y' 0 ^ 2 + y' 1 ^ 2 := hs1
    by_cases hmidA : |y 0| ≤ 1 - 2 * κ
    swap
    · push Not at hmidA
      have hy0sq : (1 - 2 * κ) ^ 2 < y 0 ^ 2 := by
        rw [← sq_abs (y 0)]
        exact pow_lt_pow_left₀ hmidA (by linarith) two_ne_zero
      have h1 : (1 - r₂) ^ 2 ≤ (1 - 2 * κ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hyNB : y ∈ NB := hNB ⟨hyband.1, by linarith [sq_nonneg (y 1)]⟩
      have hψ : ψA y = ψB y :=
        hcorner y hyA hyNB (hnear y (2 * κ) hyH.1 hyH.2 hmidA (by linarith) (by linarith))
      exact hB.inj hyNB hy'B (hψ.symm.trans heq)
    by_cases hmidB : 2 * κ ≤ whitneyAngle y' ∧ whitneyAngle y' ≤ Real.pi - 2 * κ
    swap
    · set S := Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) with hSdef
      have hS1 : S ≤ 1 := Real.sqrt_le_one.2 hy'H.1
      have hSlow : 1 - 2 * t < S := (Real.lt_sqrt (by linarith)).2 hs1'
      have hSpos : 0 < S + y' 1 := by linarith [hy'H.2]
      obtain ⟨-, -, -, hpol, -⟩ := whitneyAngle_spec
      obtain ⟨hθ, hy'0, hy'1⟩ := hpol y' hSpos
      set θ := whitneyAngle y' with hθdef
      have hsin : 0 ≤ Real.sin θ := by
        by_contra hcon
        push Not at hcon
        have : S * Real.sin θ < 0 := mul_neg_of_pos_of_neg (by linarith) hcon
        linarith [hy'H.2]
      have hθ0 : 0 ≤ θ := by
        by_contra hcon
        push Not at hcon
        have := Real.sin_neg_of_neg_of_neg_pi_lt hcon (by linarith [hθ.1])
        linarith
      have hθπ : θ ≤ Real.pi := by
        by_contra hcon
        push Not at hcon
        have h1 : 0 < Real.sin (θ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at h1
        linarith
      have key : ∀ u : ℝ, 0 ≤ u → u < 2 * κ → y' 1 = S * Real.sin u →
          1 - 2 * t - 2 * κ ^ 2 ≤ S * Real.cos u ∧ S * Real.cos u ≤ 1 ∧ y' 1 < 2 * κ := by
        intro u hu0 hu hy1u
        have hcos := Real.one_sub_sq_div_two_le_cos (x := u)
        have hcos1 := Real.cos_le_one u
        have hu2 : u ^ 2 ≤ (2 * κ) ^ 2 := pow_le_pow_left₀ hu0 hu.le 2
        have hid : (2 * κ) ^ 2 = 4 * κ ^ 2 := by ring
        have hcpos : 0 ≤ 1 - 2 * κ ^ 2 := by linarith
        have hcu : 1 - 2 * κ ^ 2 ≤ Real.cos u := by linarith
        have hsu : 0 ≤ Real.sin u := by
          by_contra hcon
          push Not at hcon
          have : S * Real.sin u < 0 := mul_neg_of_pos_of_neg (by linarith) hcon
          linarith [hy'H.2]
        refine ⟨?_, ?_, ?_⟩
        · have h1 : (1 - 2 * t) * (1 - 2 * κ ^ 2) ≤ S * Real.cos u :=
            mul_le_mul hSlow.le hcu hcpos (by linarith)
          have h2 : (1 - 2 * t) * (1 - 2 * κ ^ 2) = 1 - 2 * t - 2 * κ ^ 2 + 4 * (t * κ ^ 2) := by
            ring
          have h3 : 0 ≤ t * κ ^ 2 := mul_nonneg ht0.le (sq_nonneg κ)
          linarith
        · have h1 : S * Real.cos u ≤ S * 1 :=
            mul_le_mul_of_nonneg_left hcos1 (by linarith)
          linarith
        · have h1 : S * Real.sin u ≤ Real.sin u := mul_le_of_le_one_left hsu hS1
          have h2 := Real.sin_le hu0
          linarith
      have hmκ : 2 * t + 2 * κ ^ 2 < ρ := by linarith
      have hpair : y' ∈ NA ∧ ψA y' = ψB y' := by
        rw [not_and_or] at hmidB
        rcases hmidB with h | h
        · push Not at h
          obtain ⟨hc1, hc2, hc3⟩ := key θ hθ0 h hy'1
          have hy'NA : y' ∈ NA := hNA ⟨hy'band.1, by linarith⟩
          refine ⟨hy'NA, hcorner y' hy'NA hy'B (Or.inr (hdist y' 1 ?_ ?_))⟩
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_of_nonneg hy'H.2]; linarith
        · push Not at h
          have hsθ : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
          have hcθ : Real.cos θ = -Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; ring
          rw [hsθ] at hy'1
          rw [hcθ] at hy'0
          obtain ⟨hc1, hc2, hc3⟩ := key (Real.pi - θ) (by linarith) (by linarith) hy'1
          have hy'NA : y' ∈ NA := hNA ⟨hy'band.1, by linarith⟩
          refine ⟨hy'NA, hcorner y' hy'NA hy'B (Or.inl (hdist y' (-1) ?_ ?_))⟩
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_of_nonneg hy'H.2]; linarith
      exact hA.inj hyA hpair.1 (heq.trans hpair.2.symm)
    · exfalso
      have h1 : ψA y ∈ OA := hlocA y hyA (by linarith) hmidA
      have hS1 : Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) ≤ 1 := Real.sqrt_le_one.2 hy'H.1
      have hSlow : 1 - 2 * t < Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) :=
        (Real.lt_sqrt (by linarith)).2 hs1'
      have h2 : ψB y' ∈ OB := hlocB y' hy'B (by rw [abs_lt]; constructor <;> linarith)
        hmidB.1 hmidB.2
      rw [heq] at h1
      exact Set.disjoint_left.1 hOAB h1 h2

theorem exists_whitneyCollar (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {U₁ U₂ : Set (Fin (n - 1) → ℝ)}
    {φ₁ φ₂ : (Fin (n - 1) → ℝ) → M} (hφ₁ : D.IsCornerChart c hp hq ε ℓ x₁ U₁ φ₁)
    (hφ₂ : D.IsCornerChart c hp hq ε ℓ x₂ U₂ φ₂) {γA γB : ℝ → M} {a₁ a₂ b₁ b₂ : Fin (n - 1) → ℝ}
    {δ : ℝ} (harcs : D.IsWhitneyArcs c hp hq ε ℓ φ₁ φ₂ U₁ U₂ γA γB a₁ a₂ b₁ b₂ δ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ (N : Set (Fin 2 → ℝ)) (ψ₀ : (Fin 2 → ℝ) → M),
      whitneyBand r ⊆ N ∧ D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀ := by
  classical
  obtain ⟨hε, -, -, -, hrmq8, hpq, hball⟩ := id hv
  have hrmp8 : 8 * ε < D.rm p hp ^ 2 := hv.2.2.2.1
  have hfp : f p ∈ Ioo a b := D.inStrip p hp (D.smallBall_subset_image_ball p hp (D.p_mem_smallBall p hp))
  have hfq : f q ∈ Ioo a b := D.inStrip q hq (D.smallBall_subset_image_ball q hq (D.p_mem_smallBall q hq))
  have hac : a ≤ c := by linarith [hfp.1]
  have hcb : c ≤ b := by linarith [hfq.2]
  have hregc : ∀ x : M, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx h0
    have hu := D.unit x (by rw [mem_preimage, hx]; exact ⟨hac, hcb⟩)
      (fun p' hp' => hball x (by rw [hx]; constructor <;> linarith) p' hp')
    rw [h0] at hu
    simp at hu
  obtain ⟨OL, hOL, hSLO, hGL, hsubL⟩ := D.leftCoord_submersion hf hq hε (by linarith) hac hc₂.le
    (fun y hy x hx => hball y ⟨by linarith [hy.1], hy.2⟩ x hx)
  obtain ⟨OR, hOR, hSRO, hGR, hsubR⟩ := D.rightCoord_submersion hf hp hε (by linarith) hc₁.le hcb
    (fun y hy x hx => hball y ⟨hy.1, by linarith [hy.2]⟩ x hx)
  have hL : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ {b' : Fin (n - 1) → ℝ}, b' ≠ 0 →
      (∀ j, j < ℓ → coordN b' j = 0) → ∀ z ∈ U, φ z ∈ OL →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k))) (D.leftCoord q hq ε) (φ z)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z b') ≠ 0 := by
    intro x U φ hφ b' hb hbR z hz hzO
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    have hj' : b' j ≠ 0 := by simpa using hj
    have hcj : coordN b' j = b' j := by simp [coordN]
    have hℓj : ℓ ≤ (j : ℕ) := by
      by_contra hlt
      exact hj' (hcj ▸ hbR j (by omega))
    have hjn := j.isLt
    let i : Fin (n - (D.chart q hq).k) := ⟨(j : ℕ) - ℓ, by rw [hkq]; omega⟩
    have hGmd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)))
        (D.leftCoord q hq ε) (φ z) :=
      (hGL.contMDiffAt (hOL.mem_nhds hzO)).mdifferentiableAt (by simp)
    have hφmd : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z :=
      (hφ.smooth.contMDiffAt (hφ.isOpen_U.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hGmd hφmd
    rw [mfderiv_eq_fderiv] at hcomp
    have hFd : DifferentiableAt ℝ (D.leftCoord q hq ε ∘ φ) z :=
      (hGmd.comp z hφmd).differentiableAt
    have h1 : HasFDerivAt (fun y : Fin (n - 1) → ℝ => y j)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (D.leftCoord q hq ε ∘ φ) z)) z := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hFd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hφ.isOpen_U.mem_nhds hz] with y hy
      have := hφ.coordL y hy i
      simp only [Function.comp_apply, PiLp.proj_apply]
      rw [this]
      simp only [coordN, i]
      split_ifs with hlt
      · congr 1
        ext
        simp
        omega
      · exfalso
        simp at hlt
        omega
    have h2 := congrArg (fun T => T b') (h1.unique (hasFDerivAt_apply j z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
    intro h0
    apply hj'
    rw [← h2]
    exact (congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
      (DFunLike.congr_fun hcomp b')).trans
        ((congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) h0).trans (map_zero _))
  have hR : ∀ {x : M} {U : Set (Fin (n - 1) → ℝ)} {φ : (Fin (n - 1) → ℝ) → M},
      D.IsCornerChart c hp hq ε ℓ x U φ → ∀ {a' : Fin (n - 1) → ℝ}, a' ≠ 0 →
      (∀ j, ℓ ≤ j → coordN a' j = 0) → ∀ z ∈ U, φ z ∈ OR →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k)) (D.rightCoord p hp ε) (φ z)
        (mfderiv 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z a') ≠ 0 := by
    intro x U φ hφ a' ha haL z hz hzO
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    have hj' : a' j ≠ 0 := by simpa using hj
    have hcj : coordN a' j = a' j := by simp [coordN]
    have hℓj : (j : ℕ) < ℓ := by
      by_contra hlt
      exact hj' (hcj ▸ haL j (by omega))
    let i : Fin (D.chart p hp).k := ⟨(j : ℕ), by rw [hkp]; omega⟩
    have hGmd : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (D.chart p hp).k))
        (D.rightCoord p hp ε) (φ z) :=
      (hGR.contMDiffAt (hOR.mem_nhds hzO)).mdifferentiableAt (by simp)
    have hφmd : MDifferentiableAt 𝓘(ℝ, Fin (n - 1) → ℝ) I φ z :=
      (hφ.smooth.contMDiffAt (hφ.isOpen_U.mem_nhds hz)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp z hGmd hφmd
    rw [mfderiv_eq_fderiv] at hcomp
    have hFd : DifferentiableAt ℝ (D.rightCoord p hp ε ∘ φ) z :=
      (hGmd.comp z hφmd).differentiableAt
    have h1 : HasFDerivAt (fun y : Fin (n - 1) → ℝ => y j)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (D.rightCoord p hp ε ∘ φ) z)) z := by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hFd.hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hφ.isOpen_U.mem_nhds hz] with y hy
      have := hφ.coordR y hy i
      simp only [Function.comp_apply, PiLp.proj_apply]
      rw [this]
      simp [coordN, i]
    have h2 := congrArg (fun T => T a') (h1.unique (hasFDerivAt_apply j z))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h2
    intro h0
    apply hj'
    rw [← h2]
    exact (congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
      (DFunLike.congr_fun hcomp a')).trans
        ((congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) h0).trans (map_zero _))
  have hδ := harcs.hδ
  have hsegcpt : ∀ v : Fin (n - 1) → ℝ, IsCompact ((fun s : ℝ => s • v) '' Icc 0 (δ / 2)) :=
    fun v => isCompact_Icc.image (continuous_id.smul continuous_const)
  have hsegA₁ : (fun s : ℝ => s • a₁) '' Icc 0 (δ / 2) ⊆ U₁ := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (harcs.endA₁ (s - 1) (by rw [sub_add_cancel, abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
    rwa [sub_add_cancel] at h
  have hsegA₂ : (fun s : ℝ => s • a₂) '' Icc 0 (δ / 2) ⊆ U₂ := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (harcs.endA₂ (1 - s) (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
    rwa [sub_sub_cancel] at h
  have hsegB₂ : (fun s : ℝ => s • b₂) '' Icc 0 (δ / 2) ⊆ U₂ := by
    rintro _ ⟨s, hs, rfl⟩
    exact (harcs.endB₂ s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
  have hsegB₁ : (fun s : ℝ => s • b₁) '' Icc 0 (δ / 2) ⊆ U₁ := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (harcs.endB₁ (Real.pi - s) (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])).1
    rwa [sub_sub_cancel] at h
  have hreg₁ : ∀ z ∈ U₁, mfderiv I 𝓘(ℝ, ℝ) f (φ₁ z) ≠ 0 := fun z hz => hregc _ (hφ₁.level z hz)
  have hreg₂ : ∀ z ∈ U₂, mfderiv I 𝓘(ℝ, ℝ) f (φ₂ z) ≠ 0 := fun z hz => hregc _ (hφ₂.level z hz)
  obtain ⟨Xb₁, Vb₁, hVb₁o, hKb₁, hVb₁U, hXb₁⟩ := exists_levelField_chartDir hf hφ₁.isOpen_U
    hφ₁.smooth hφ₁.immersion hφ₁.inj hφ₁.level hreg₁ hφ₁.open_image b₁ (hsegcpt a₁) hsegA₁
  obtain ⟨Xb₂, Vb₂, hVb₂o, hKb₂, hVb₂U, hXb₂⟩ := exists_levelField_chartDir hf hφ₂.isOpen_U
    hφ₂.smooth hφ₂.immersion hφ₂.inj hφ₂.level hreg₂ hφ₂.open_image b₂ (hsegcpt a₂) hsegA₂
  obtain ⟨Xa₂, Va₂, hVa₂o, hKa₂, hVa₂U, hXa₂⟩ := exists_levelField_chartDir hf hφ₂.isOpen_U
    hφ₂.smooth hφ₂.immersion hφ₂.inj hφ₂.level hreg₂ hφ₂.open_image a₂ (hsegcpt b₂) hsegB₂
  obtain ⟨Xa₁, Va₁, hVa₁o, hKa₁, hVa₁U, hXa₁⟩ := exists_levelField_chartDir hf hφ₁.isOpen_U
    hφ₁.smooth hφ₁.immersion hφ₁.inj hφ₁.level hreg₁ hφ₁.open_image a₁ (hsegcpt b₁) hsegB₁
  have hseg : ∀ (v : Fin (n - 1) → ℝ) (s : ℝ), 0 ≤ s → s ≤ δ / 2 →
      s • v ∈ (fun s : ℝ => s • v) '' Icc 0 (δ / 2) := fun v s h0 h1 => ⟨s, ⟨h0, h1⟩, rfl⟩
  set δA : ℝ := min (δ / 2) (1 / 2) with hδA_def
  have hδA : 0 < δA := lt_min (by linarith) (by norm_num)
  have hδA₁ : δA ≤ δ / 2 := min_le_left _ _
  have hδA₂ : δA ≤ 1 / 2 := min_le_right _ _
  obtain ⟨X, hXtr, ⟨W₁, hW₁, hXW₁⟩, ⟨W₂, hW₂, hXW₂⟩⟩ := exists_levelField_arc hf
    (s := n - (D.chart q hq).k) (by rw [hkq]; omega) harcs.smoothA.continuous (t₀ := -1) (t₁ := 1)
    hδA (by linarith) harcs.injA (fun t ht => (hsubL _ (harcs.memA t ht).1).1) hOL
    (fun t ht => hSLO (harcs.memA t ht).1) hGL (fun t ht => (hsubL _ (harcs.memA t ht).1).2)
    Xb₁ Xb₂ (by
      intro t ht
      have hmem := (harcs.memA t ⟨ht.1, by linarith [ht.2]⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endA₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXb₁ _ (hKb₁ (hseg a₁ (t + 1) (by linarith [ht.1]) (by linarith [ht.2])))]
      exact hL hφ₁ harcs.dirB.1 harcs.dirB.2.2.1 _ hzU (hSLO hmem))
    (by
      intro t ht
      have hmem := (harcs.memA t ⟨by linarith [ht.1], ht.2⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endA₂ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXb₂ _ (hKb₂ (hseg a₂ (1 - t) (by linarith [ht.2]) (by linarith [ht.1])))]
      exact hL hφ₂ harcs.dirB.2.1 harcs.dirB.2.2.2 _ hzU (hSLO hmem))
  have hpi3 := Real.pi_gt_three
  set δB : ℝ := min (δ / 2) 1 with hδB_def
  have hδB : 0 < δB := lt_min (by linarith) (by norm_num)
  have hδB₁ : δB ≤ δ / 2 := min_le_left _ _
  have hδB₂ : δB ≤ 1 := min_le_right _ _
  obtain ⟨X', hX'tr, ⟨W₁', hW₁', hX'W₁⟩, ⟨W₂', hW₂', hX'W₂⟩⟩ := exists_levelField_arc hf
    (s := (D.chart p hp).k) (by rw [hkp]; omega) harcs.smoothB.continuous (t₀ := 0)
    (t₁ := Real.pi) hδB (by linarith) harcs.injB (fun t ht => (hsubR _ (harcs.memB t ht).1).1) hOR
    (fun t ht => hSRO (harcs.memB t ht).1) hGR (fun t ht => (hsubR _ (harcs.memB t ht).1).2)
    Xa₂ Xa₁ (by
      intro t ht
      have hmem := (harcs.memB t ⟨ht.1, by linarith [ht.2]⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endB₂ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXa₂ _ (hKa₂ (hseg b₂ t (by linarith [ht.1]) (by linarith [ht.2])))]
      exact hR hφ₂ harcs.dirA.2.1 harcs.dirA.2.2.2 _ hzU (hSRO hmem))
    (by
      intro t ht
      have hmem := (harcs.memB t ⟨by linarith [ht.1], ht.2⟩).1
      obtain ⟨hzU, hγ⟩ := harcs.endB₁ t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      rw [hγ] at hmem ⊢
      rw [hXa₁ _ (hKa₁ (hseg b₁ (Real.pi - t) (by linarith [ht.2]) (by linarith [ht.1])))]
      exact hR hφ₁ harcs.dirA.1 harcs.dirA.2.2.1 _ hzU (hSRO hmem))
  have hφ₁c := hφ₁.smooth.continuousOn
  have hφ₂c := hφ₂.smooth.continuousOn
  have hγA₁ : γA (-1) = φ₁ 0 := by
    have h := (harcs.endA₁ (-1) (by norm_num; linarith)).2
    simpa using h
  have hγA₂ : γA 1 = φ₂ 0 := by
    have h := (harcs.endA₂ 1 (by norm_num; linarith)).2
    simpa using h
  have hγB₂ : γB 0 = φ₂ 0 := by
    have h := (harcs.endB₂ 0 (by norm_num; linarith)).2
    simpa using h
  have hγB₁ : γB Real.pi = φ₁ 0 := by
    have h := (harcs.endB₁ Real.pi (by norm_num; linarith)).2
    simpa using h
  have h0mem : ∀ v : Fin (n - 1) → ℝ, (0 : Fin (n - 1) → ℝ) ∈ (fun s : ℝ => s • v) '' Icc 0 (δ / 2) :=
    fun v => ⟨0, ⟨le_refl _, by linarith⟩, zero_smul _ _⟩
  have hint₁ : φ₁ 0 ∈ interior W₁ :=
    subset_interior_iff_mem_nhdsSet.mpr hW₁ ⟨-1, ⟨le_refl _, by linarith⟩, hγA₁⟩
  have hint₂ : φ₂ 0 ∈ interior W₂ :=
    subset_interior_iff_mem_nhdsSet.mpr hW₂ ⟨1, ⟨by linarith, le_refl _⟩, hγA₂⟩
  have hint₁' : φ₂ 0 ∈ interior W₁' :=
    subset_interior_iff_mem_nhdsSet.mpr hW₁' ⟨0, ⟨le_refl _, by linarith⟩, hγB₂⟩
  have hint₂' : φ₁ 0 ∈ interior W₂' :=
    subset_interior_iff_mem_nhdsSet.mpr hW₂' ⟨Real.pi, ⟨by linarith, le_refl _⟩, hγB₁⟩
  obtain ⟨ρA, r₁, hρA, hr₁, NA, ψA, hNA, hA, hA₁, hA₂, hAloc⟩ := D.exists_diameterStrip hf hp hq
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hφ₁ hφ₂ harcs X
    (V₁ := Vb₁ ∩ (U₁ ∩ φ₁ ⁻¹' interior W₁)) (V₂ := Vb₂ ∩ (U₂ ∩ φ₂ ⁻¹' interior W₂))
    (hVb₁o.inter (hφ₁c.isOpen_inter_preimage hφ₁.isOpen_U isOpen_interior))
    (hVb₂o.inter (hφ₂c.isOpen_inter_preimage hφ₂.isOpen_U isOpen_interior))
    ⟨hKb₁ (h0mem a₁), hφ₁.zero_mem, hint₁⟩ ⟨hKb₂ (h0mem a₂), hφ₂.zero_mem, hint₂⟩
    (fun z hz => hz.2.1) (fun z hz => hz.2.1)
    (fun z hz => (hXW₁ _ (interior_subset hz.2.2)).trans (hXb₁ z hz.1))
    (fun z hz => (hXW₂ _ (interior_subset hz.2.2)).trans (hXb₂ z hz.1)) hXtr
  obtain ⟨ρB, r₂, hρB, hr₂, hr₂1, NB, ψB, hNB, hB, hB₁, hB₂, hBloc⟩ := D.exists_circleStrip hf hp hq
    hkp hkq h6 hℓ hℓn hv hc₁ hc₂ hφ₁ hφ₂ harcs X'
    (V₁ := Va₁ ∩ (U₁ ∩ φ₁ ⁻¹' interior W₂')) (V₂ := Va₂ ∩ (U₂ ∩ φ₂ ⁻¹' interior W₁'))
    (hVa₁o.inter (hφ₁c.isOpen_inter_preimage hφ₁.isOpen_U isOpen_interior))
    (hVa₂o.inter (hφ₂c.isOpen_inter_preimage hφ₂.isOpen_U isOpen_interior))
    ⟨hKa₁ (h0mem b₁), hφ₁.zero_mem, hint₂'⟩ ⟨hKa₂ (h0mem b₂), hφ₂.zero_mem, hint₁'⟩
    (fun z hz => hz.2.1) (fun z hz => hz.2.1)
    (fun z hz => (hX'W₂ _ (interior_subset hz.2.2)).trans (hXa₁ z hz.1))
    (fun z hz => (hX'W₁ _ (interior_subset hz.2.2)).trans (hXa₂ z hz.1)) hX'tr
  have hρ : 0 < min ρA ρB := lt_min hρA hρB
  obtain ⟨r, hr, hr4, hcov, hEq, hsep⟩ := D.whitneyStrips_separated hp hq hφ₁ hφ₂ harcs hρ hr₁ hr₂
    hr₂1 hNA hA (fun y hy hd => hA₁ y hy (hd.trans_le (min_le_left _ _)))
    (fun y hy hd => hA₂ y hy (hd.trans_le (min_le_left _ _))) hAloc hNB hB
    (fun y hy hd => hB₁ y hy (hd.trans_le (min_le_right _ _)))
    (fun y hy hd => hB₂ y hy (hd.trans_le (min_le_right _ _))) hBloc
  have hAo : IsOpen (NA ∩ {y : Fin 2 → ℝ | |y 1| < 2 * r}) :=
    hA.isOpen_N.inter (isOpen_lt (f := fun y : Fin 2 → ℝ => |y 1|) (by fun_prop) continuous_const)
  have hBo : IsOpen (NB ∩ {y : Fin 2 → ℝ | (1 - 2 * r) ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧
      y 0 ^ 2 + y 1 ^ 2 < (1 + 2 * r) ^ 2 ∧ -(2 * r) < y 1}) := by
    have hq2 : Continuous fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 := by fun_prop
    have hy1 : Continuous fun y : Fin 2 → ℝ => y 1 := continuous_apply 1
    exact hB.isOpen_N.inter ((isOpen_lt continuous_const hq2).inter
      ((isOpen_lt hq2 continuous_const).inter (isOpen_lt continuous_const hy1)))
  have hKc : IsCompact (whitneyBand r) := by
    have hq2 : Continuous fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 := by fun_prop
    have hy1 : Continuous fun y : Fin 2 → ℝ => y 1 := continuous_apply 1
    apply Metric.isCompact_of_isClosed_isBounded
    · have e : whitneyBand r = ({y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} ∩ {y | 0 ≤ y 1}) ∩
          ({y | y 1 ≤ r} ∪ {y | (1 - r) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2}) := by
        ext y
        simp [whitneyBand, whitneyHalf]
      rw [e]
      exact ((isClosed_le hq2 continuous_const).inter (isClosed_le continuous_const hy1)).inter
        ((isClosed_le hy1 continuous_const).union (isClosed_le continuous_const hq2))
    · rw [isBounded_iff_forall_norm_le]
      refine ⟨1, fun y hy => ?_⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := hy
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  obtain ⟨N, ψ₀, hKN, hcol⟩ := D.glue_whitneyCollars hp hq hA hB hAo hBo inter_subset_left
    inter_subset_left hEq hKc hcov hsep
  exact ⟨r, hr, hr4, N, ψ₀, hKN, hcol⟩

theorem exists_whitney_smoothing (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {c κ : ℝ} (hκ : 0 < κ) (hcκ : a ≤ c - κ ∧ c + κ ≤ b)
    (hU : ∀ y, f y ∈ Icc (c - κ) (c + κ) → ∀ x hx, y ∉ D.smallBall x hx)
    {r : ℝ} (hr : 0 < r) {N : Set (Fin 2 → ℝ)} (hNo : IsOpen N) (hN : whitneyBand r ⊆ N)
    {ψ₀ : (Fin 2 → ℝ) → M} (hψ₀ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₀ N)
    (hψ₀c : ∀ y ∈ N, f (ψ₀ y) = c) {F : (Fin 2 → ℝ) → M} (hF : ContinuousOn F whitneyHalf)
    (hFc : ∀ y ∈ whitneyHalf, f (F y) = c) (hFψ : ∀ y ∈ whitneyBand (r / 2), F y = ψ₀ y)
    {O : Set M} (hO : IsOpen O)
    (hFO : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) → F y ∈ O) :
    ∃ (W₁ N' : Set (Fin 2 → ℝ)) (ψ₁ : (Fin 2 → ℝ) → M), IsOpen W₁ ∧ whitneyHalf ⊆ W₁ ∧
      ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₁ W₁ ∧ (∀ y ∈ W₁, f (ψ₁ y) = c) ∧
      IsOpen N' ∧ whitneyBand (r / 4) ⊆ N' ∧ N' ⊆ N ∩ W₁ ∧ (∀ y ∈ N', ψ₁ y = ψ₀ y) ∧
      ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) → ψ₁ y ∈ O := by
  classical
  have hfc : Continuous f := hf.continuous
  have hcIcc : c ∈ Icc a b := ⟨by linarith [hcκ.1], by linarith [hcκ.2]⟩
  have hhalf1 : ∀ y ∈ whitneyHalf, 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ |y 0| ≤ 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    refine ⟨h2, ?_, ?_, h1⟩
    · nlinarith [sq_nonneg (y 0)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y 1)]
  have hband_mono : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → whitneyBand t ⊆ whitneyBand t' := by
    intro t t' ht htt' y hy
    obtain ⟨hyH, hy'⟩ := hy
    obtain ⟨h0, h1, -, h3⟩ := hhalf1 y hyH
    refine ⟨hyH, ?_⟩
    rcases hy' with hy' | hy'
    · exact Or.inl (hy'.trans htt')
    · rcases le_or_gt t' 1 with ht' | ht'
      · right
        have : (1 - t') ^ 2 ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith
      · left; linarith
  have hhalf_closed : IsClosed whitneyHalf := by
    have h1 : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le continuous_const (continuous_apply 1))
  have hhalf_cpt : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded hhalf_closed ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
    intro y hy
    obtain ⟨h0, h1, h2, -⟩ := hhalf1 y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using h2
    · simp [Real.norm_eq_abs, abs_of_nonneg h0, h1]
  have hband_closed : ∀ t : ℝ, IsClosed (whitneyBand t) := by
    intro t
    have h1 : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
    exact hhalf_closed.inter ((isClosed_le (continuous_apply 1) continuous_const).union
      (isClosed_le continuous_const h1))
  have hband_cpt : ∀ t : ℝ, IsCompact (whitneyBand t) := fun t =>
    hhalf_cpt.of_isClosed_subset (hband_closed t) (fun y hy => hy.1)
  rcases le_or_gt 2 r with hr2 | hr2
  · have hall : ∀ t, 1 ≤ t → whitneyBand t = whitneyHalf := by
      intro t ht
      ext y
      refine ⟨fun hy => hy.1, fun hy => ⟨hy, Or.inl ?_⟩⟩
      linarith [(hhalf1 y hy).2.1]
    have hHN : whitneyHalf ⊆ N := (hall r (by linarith)) ▸ hN
    refine ⟨N, N, ψ₀, hNo, hHN, hψ₀, hψ₀c, hNo, ?_, fun y hy => ⟨hy, hy⟩, fun _ _ => rfl, ?_⟩
    · exact (fun y hy => hN (hband_mono (r / 4) r (by linarith) (by linarith) hy))
    · intro y hy hy4
      rw [← hFψ y (by rw [hall (r / 2) (by linarith)]; exact hy)]
      exact hFO y hy hy4
  have hnrm : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  set s : ℝ := 7 * r / 16 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : 0 < 1 - s := by rw [hs]; linarith
  set S : Set (Fin 2 → ℝ) := {y | s ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - s) ^ 2} with hSdef
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (continuous_apply 1)).inter (isClosed_le hnrm continuous_const)
  have hS_half : S ⊆ whitneyHalf := by
    intro y hy
    refine ⟨hy.2.trans ?_, hs0.le.trans hy.1⟩
    exact pow_le_one₀ hs1.le (by linarith)
  have hS_int : {y : Fin 2 → ℝ | s < y 1 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 - s) ^ 2} ⊆ interior S := by
    refine interior_maximal (fun y hy => ⟨hy.1.le, hy.2.le⟩) ?_
    exact (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt hnrm continuous_const)
  have hcore : ∀ y ∈ whitneyHalf, y ∉ interior S → y ∈ whitneyBand (r / 2) := by
    intro y hy hyS
    refine ⟨hy, ?_⟩
    by_contra hcon
    push Not at hcon
    apply hyS
    apply hS_int
    refine ⟨by rw [hs]; linarith [hcon.1], ?_⟩
    have h1 : (1 - r / 2) ^ 2 < (1 - s) ^ 2 := by
      have : 0 < 1 - r / 2 := by linarith
      exact pow_lt_pow_left₀ (by rw [hs]; linarith) this.le two_ne_zero
    linarith [hcon.2]
  set G : (Fin 2 → ℝ) → M := S.piecewise F ψ₀ with hGdef
  set W : Set (Fin 2 → ℝ) := N ∪ interior S with hWdef
  have hWo : IsOpen W := hNo.union isOpen_interior
  have hHW : whitneyHalf ⊆ W := by
    intro y hy
    by_cases hyS : y ∈ interior S
    · exact Or.inr hyS
    · exact Or.inl (hN (hband_mono (r / 2) r (by linarith) (by linarith) (hcore y hy hyS)))
  have hGc : ContinuousOn G W := by
    refine ContinuousOn.piecewise ?_ ?_ ?_
    · intro y hy
      have hyS : y ∈ S := hS_closed.frontier_subset hy.2
      have hyi : y ∉ interior S := fun h => hy.2.2 h
      exact hFψ y (hcore y (hS_half hyS) hyi)
    · rw [hS_closed.closure_eq]
      exact hF.mono (fun y hy => hS_half hy.2)
    · refine hψ₀.continuousOn.mono ?_
      rintro y ⟨hyW, hyc⟩
      rw [closure_compl] at hyc
      rcases hyW with hyN | hyi
      · exact hyN
      · exact absurd hyi hyc
  have hGlev : ∀ y ∈ W, f (G y) = c := by
    intro y hy
    by_cases hyS : y ∈ S
    · rw [hGdef, Set.piecewise_eq_of_mem _ _ _ hyS]; exact hFc y (hS_half hyS)
    · rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hyS]
      rcases hy with hyN | hyi
      · exact hψ₀c y hyN
      · exact absurd (interior_subset hyi) hyS
  have hGF : ∀ y ∈ whitneyHalf, G y = F y := by
    intro y hy
    by_cases hyS : y ∈ S
    · rw [hGdef, Set.piecewise_eq_of_mem _ _ _ hyS]
    · rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hyS]
      exact (hFψ y (hcore y hy (fun h => hyS (interior_subset h)))).symm
  have hGψ : ∀ y, y ∉ S → G y = ψ₀ y := fun y hy => by
    rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hy]
  set Kf : ℝ → Set (Fin 2 → ℝ) := fun η => {y | y 0 ^ 2 + y 1 ^ 2 ≤ (1 + η) ^ 2 ∧ -η ≤ y 1}
    with hKf
  have hKf_closed : ∀ η, IsClosed (Kf η) := fun η =>
    (isClosed_le hnrm continuous_const).inter (isClosed_le continuous_const (continuous_apply 1))
  have hKf_cpt : ∀ η : ℝ, 0 ≤ η → η ≤ 1 → IsCompact (Kf η) := by
    intro η h0 h1
    refine Metric.isCompact_of_isClosed_isBounded (hKf_closed η) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2)).subset ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have e0 : |y 0| ≤ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (y 1)], by nlinarith [sq_nonneg (y 1)]⟩
    have e1 : |y 1| ≤ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (y 0)], by nlinarith [sq_nonneg (y 0)]⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using e0
    · simpa [Real.norm_eq_abs] using e1
  obtain ⟨m, hmW⟩ : ∃ m : ℕ, Kf (1 / ((m : ℝ) + 1)) ⊆ W := by
    have hanti : Antitone (fun m : ℕ => Kf (1 / ((m : ℝ) + 1))) := by
      intro i j hij y hy
      have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      have hpos : 0 ≤ 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨h1, h2⟩ := hy
      exact ⟨h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2), by linarith⟩
    refine exists_subset_nhds_of_isCompact' hanti.directed_ge
      (fun i => hKf_cpt _ (by positivity) ?_) (fun i => hKf_closed _) ?_
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · refine hWo.mem_nhdsSet.2 (fun y hy => hHW ?_)
      rw [mem_iInter] at hy
      refine ⟨?_, ?_⟩
      · by_contra hcon
        push Not at hcon
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (y 0 ^ 2 + y 1 ^ 2 - 1) / 3 by linarith)
        obtain ⟨h1, -⟩ := hy k
        have he0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
        have he1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hsq : (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 / ((k : ℝ) + 1) :=
          pow_le_of_le_one he0.le he1 two_ne_zero
        have hexp : (1 + 1 / ((k : ℝ) + 1)) ^ 2 =
            1 + 2 * (1 / ((k : ℝ) + 1)) + (1 / ((k : ℝ) + 1)) ^ 2 := by ring
        linarith
      · by_contra hcon
        push Not at hcon
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < -y 1 by linarith)
        obtain ⟨-, h2⟩ := hy k
        linarith
  set η : ℝ := 1 / ((m : ℝ) + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K : Set (Fin 2 → ℝ) := Kf η with hK
  have hKW : K ⊆ W := hmW
  have hHK : whitneyHalf ⊆ K := by
    intro y hy
    obtain ⟨h0, -, -, h3⟩ := hhalf1 y hy
    exact ⟨h3.trans (one_le_pow₀ (by linarith)), by linarith⟩
  set w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => y + (max (y 1) (-η) - y 1) • Pi.single 1 1
    with hw
  have hw0 : ∀ y, w y 0 = y 0 := fun y => by simp [hw]
  have hw1 : ∀ y, w y 1 = max (y 1) (-η) := fun y => by simp [hw]
  have hwc : Continuous w := by
    rw [hw]
    exact continuous_id.add
      (((continuous_apply 1).max continuous_const).sub (continuous_apply 1) |>.smul continuous_const)
  set lam : (Fin 2 → ℝ) → ℝ := fun y =>
    (1 + η) / max (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) with hlam
  set ρ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y => lam y • w y with hρ
  have hρc : Continuous ρ := by
    have h1 : Continuous (fun y => Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) :=
      (((continuous_apply 0).comp hwc).pow 2 |>.add (((continuous_apply 1).comp hwc).pow 2)).sqrt
    have h2 : Continuous lam := continuous_const.div (continuous_const.max h1)
      (fun y => (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne')
    exact h2.smul hwc
  have hρK : ∀ y, ρ y ∈ K := by
    intro y
    have hm : 0 < max (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (w y 0)) (sq_nonneg (w y 1)))
    have hsq0 := Real.sqrt_nonneg (w y 0 ^ 2 + w y 1 ^ 2)
    have hle := le_max_right (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2))
    have hle' := le_max_left (1 + η) (Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2))
    have hl0 : 0 < lam y := div_pos (by linarith) hm
    have hl1 : lam y ≤ 1 := (div_le_one hm).2 hle'
    have hlnw : lam y * Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2) ≤ 1 + η := by
      rw [hlam, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left hle (by linarith)
    have hwη : -η ≤ w y 1 := by rw [hw1]; exact le_max_right _ _
    refine ⟨?_, ?_⟩
    · change (lam y • w y) 0 ^ 2 + (lam y • w y) 1 ^ 2 ≤ (1 + η) ^ 2
      simp only [Pi.smul_apply, smul_eq_mul]
      have : (lam y * w y 0) ^ 2 + (lam y * w y 1) ^ 2 =
          (lam y * Real.sqrt (w y 0 ^ 2 + w y 1 ^ 2)) ^ 2 := by
        rw [mul_pow (lam y) (Real.sqrt _), hsq]; ring
      rw [this]
      exact pow_le_pow_left₀ (mul_nonneg hl0.le hsq0) hlnw 2
    · change -η ≤ (lam y • w y) 1
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases le_or_gt 0 (w y 1) with h | h
      · linarith [mul_nonneg hl0.le h]
      · linarith [mul_le_mul_of_nonpos_right hl1 h.le]
  have hρid : ∀ y ∈ K, ρ y = y := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    have hwy : w y = y := by
      rw [hw]
      simp only
      rw [max_eq_left h2, sub_self, zero_smul, add_zero]
    have hlam1 : lam y = 1 := by
      rw [hlam]
      simp only
      rw [hwy]
      have : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ 1 + η := by
        rw [Real.sqrt_le_left (by linarith)]
        exact h1
      rw [max_eq_left this, div_self (by linarith)]
    change lam y • w y = y
    rw [hlam1, hwy, one_smul]
  set T : ℝ → ℝ := fun θ => 4 / Real.pi * Real.arcsin (Real.sin (2 * Real.pi * θ)) with hT
  have hTc : Continuous T := by
    rw [hT]
    exact continuous_const.mul (Real.continuous_arcsin.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hTper : ∀ θ, T (θ + 1) = T θ := by
    intro θ
    simp only [hT]
    rw [show 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hTid : ∀ x : ℝ, |x| ≤ 2 → T (x / 8) = x := by
    intro x hx
    rw [abs_le] at hx
    simp only [hT]
    have hpi := Real.pi_pos
    have e1 := mul_le_mul_of_nonneg_left hx.1 hpi.le
    have e2 := mul_le_mul_of_nonneg_left hx.2 hpi.le
    rw [show 2 * Real.pi * (x / 8) = Real.pi * x / 4 by ring, Real.arcsin_sin
      (by linarith) (by linarith)]
    field_simp
  have hTsm : ∀ θ, |T θ| < 2 → ContDiffAt ℝ ∞ T θ := by
    intro θ hθ
    have hpi := Real.pi_pos
    have hne1 : Real.sin (2 * Real.pi * θ) ≠ 1 := by
      intro h
      simp only [hT, h, Real.arcsin_one] at hθ
      rw [show 4 / Real.pi * (Real.pi / 2) = 2 by field_simp; ring, abs_of_pos two_pos] at hθ
      exact lt_irrefl _ hθ
    have hne2 : Real.sin (2 * Real.pi * θ) ≠ -1 := by
      intro h
      simp only [hT, h, Real.arcsin_neg_one] at hθ
      rw [show 4 / Real.pi * -(Real.pi / 2) = -2 by field_simp; ring, abs_neg,
        abs_of_pos two_pos] at hθ
      exact lt_irrefl _ hθ
    have h1 : ContDiffAt ℝ ∞ (fun θ : ℝ => Real.sin (2 * Real.pi * θ)) θ :=
      Real.contDiff_sin.contDiffAt.comp θ (contDiffAt_const.mul contDiffAt_id)
    have h2 : ContDiffAt ℝ ∞ (fun θ : ℝ => Real.arcsin (Real.sin (2 * Real.pi * θ))) θ :=
      ContDiffAt.comp (g := Real.arcsin) θ (Real.contDiffAt_arcsin hne2 hne1) h1
    exact contDiffAt_const.mul h2
  set h : ℝ → ℝ := fun s => max 0 (min 1 (min (16 * s - 1) (15 - 16 * s))) with hh
  have hhc : Continuous h := by rw [hh]; fun_prop
  have hh1 : ∀ s : ℝ, 1 / 8 ≤ s → s ≤ 7 / 8 → h s = 1 := by
    intro s h1 h2
    simp only [hh]
    rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  have hh0 : ∀ s : ℝ, s < 1 / 16 ∨ 15 / 16 < s → h s = 0 := by
    intro s hs'
    simp only [hh]
    apply max_eq_left
    rcases hs' with h1 | h1
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  set Y : ℝ × ℝ → (Fin 2 → ℝ) := fun q =>
    T q.1 • Pi.single 0 1 + (8 * q.2 - 4) • Pi.single 1 1 with hY
  have hY0 : ∀ q, Y q 0 = T q.1 := fun q => by simp [hY]
  have hY1 : ∀ q, Y q 1 = 8 * q.2 - 4 := fun q => by simp [hY]
  have hYc : Continuous Y := by
    rw [hY]
    exact ((hTc.comp continuous_fst).smul continuous_const).add
      ((continuous_const.mul continuous_snd |>.sub continuous_const).smul continuous_const)
  have hYper : ∀ θ s, Y (θ + 1, s) = Y (θ, s) := fun θ s => by simp only [hY, hTper]
  have hYe : ∀ y : Fin 2 → ℝ, |y 0| ≤ 2 → Y (y 0 / 8, (y 1 + 4) / 8) = y := by
    intro y hy
    funext i
    fin_cases i
    · simp [hY, hTid _ hy]
    · simp [hY]; ring
  set V₀ : Set (Fin 2 → ℝ) := (N \ S) ∩ {y | y 0 ^ 2 + y 1 ^ 2 < (1 + η) ^ 2 ∧ -η < y 1} ∩
    {y | |y 0| < 2 ∧ |y 1| < 3} with hV₀
  have hV₀o : IsOpen V₀ := by
    refine ((hNo.sdiff hS_closed).inter ?_).inter ?_
    · exact (isOpen_lt hnrm continuous_const).inter (isOpen_lt continuous_const (continuous_apply 1))
    · exact (isOpen_lt (continuous_apply 0).abs continuous_const).inter
        (isOpen_lt (continuous_apply 1).abs continuous_const)
  have hV₀K : V₀ ⊆ K := fun y hy => ⟨hy.1.2.1.le, hy.1.2.2.le⟩
  have hbandV₀ : whitneyBand (3 * r / 8) ⊆ V₀ := by
    intro y hy
    obtain ⟨h0, h1, h2, h3⟩ := hhalf1 y hy.1
    refine ⟨⟨⟨hN (hband_mono _ r (by positivity) (by linarith) hy), ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨hS1, hS2⟩
      rcases hy.2 with h | h
      · rw [hs] at hS1; linarith
      · have : (1 - s) ^ 2 < (1 - 3 * r / 8) ^ 2 :=
          pow_lt_pow_left₀ (by rw [hs]; linarith) hs1.le two_ne_zero
        linarith
    · exact h3.trans_lt (one_lt_pow₀ (by linarith) two_ne_zero)
    · linarith
    · linarith
    · rw [abs_lt]; constructor <;> linarith
  obtain ⟨δ, hδ, hδV⟩ := (hband_cpt (3 * r / 8)).exists_cthickening_subset_open hV₀o hbandV₀
  set Pb : Set (Fin 2 → ℝ) := Metric.cthickening δ (whitneyBand (3 * r / 8)) with hPb
  set Fam : ℝ → ℝ → M := fun θ s => G (ρ (h s • Y (θ, s))) with hFam
  have hFamc : Continuous (Function.uncurry Fam) := by
    have h1 : Continuous (fun q : ℝ × ℝ => ρ (h q.2 • Y q)) :=
      hρc.comp ((hhc.comp continuous_snd).smul hYc)
    exact hGc.comp_continuous h1 (fun q => hKW (hρK _))
  have hFamper : ∀ θ s, Fam (θ + 1) s = Fam θ s := fun θ s => by simp only [hFam, hYper]
  have hFamlev : ∀ θ s, f (Fam θ s) = c := fun θ s => hGlev _ (hKW (hρK _))
  set U₁ : Set (ℝ × ℝ) := {q | q.2 < 1 / 16 ∨ 15 / 16 < q.2} with hU₁
  set U₂ : Set (ℝ × ℝ) := {q | 1 / 8 < q.2 ∧ q.2 < 7 / 8 ∧ Y q ∈ V₀} with hU₂
  have hU₁o : IsOpen U₁ :=
    (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
  have hU₂o : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter (hV₀o.preimage hYc))
  have hFamU₁ : ∀ q ∈ U₁, Function.uncurry Fam q = G (ρ 0) := by
    intro q hq
    change G (ρ (h q.2 • Y q)) = G (ρ 0)
    rw [hh0 q.2 hq, zero_smul]
  have hFamU₂ : ∀ q ∈ U₂, Function.uncurry Fam q = ψ₀ (Y q) := by
    intro q hq
    change G (ρ (h q.2 • Y q)) = ψ₀ (Y q)
    rw [hh1 q.2 (by linarith [hq.1]) (by linarith [hq.2.1]), one_smul, hρid _ (hV₀K hq.2.2)]
    exact hGψ _ hq.2.2.1.1.2
  have hYsm : ContDiffOn ℝ ∞ Y U₂ := by
    intro q hq
    have hT2 : |T q.1| < 2 := by rw [← hY0]; exact hq.2.2.2.1
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => T q.1) q :=
      ContDiffAt.comp (g := T) q (hTsm _ hT2) contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ Y q := by
      rw [hY]
      exact (h1.smul contDiffAt_const).add
        (((contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const).smul contDiffAt_const)
    exact h2.contDiffWithinAt
  have hFamsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Fam) (U₁ ∪ U₂) := by
    have hA1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Fam) U₁ :=
      contMDiffOn_const.congr hFamU₁
    have hA2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry Fam) U₂ := by
      refine ContMDiffOn.congr ?_ hFamU₂
      exact hψ₀.comp hYsm.contMDiffOn (fun q hq => hq.2.2.1.1.1)
    intro q hq
    rcases hq with hq | hq
    · exact ((hA1.contMDiffAt (hU₁o.mem_nhds hq))).contMDiffWithinAt
    · exact ((hA2.contMDiffAt (hU₂o.mem_nhds hq))).contMDiffWithinAt
  set P : Set (ℝ × ℝ) := {q | q.2 ≤ 0 ∨ 1 ≤ q.2} ∪ Y ⁻¹' Pb with hP
  have hPc : IsClosed P :=
    ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const continuous_snd)).union
      (Metric.isClosed_cthickening.preimage hYc)
  have hPU : P ⊆ U₁ ∪ U₂ := by
    rintro q (hq | hq)
    · left
      rcases hq with hq | hq
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · right
      have hq' := hδV hq
      have h3 := hq'.2.2
      rw [hY1, abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2], hq'⟩
  have hUper : ∀ θ s, (θ, s) ∈ U₁ ∪ U₂ ↔ (θ + 1, s) ∈ U₁ ∪ U₂ := by
    intro θ s
    simp only [hU₁, hU₂, mem_union, mem_ofPred_eq, hYper]
  have hPper : ∀ θ s, (θ, s) ∈ P ↔ (θ + 1, s) ∈ P := by
    intro θ s
    simp only [hP, mem_union, mem_ofPred_eq, mem_preimage, hYper]
  have hPs : ∀ θ s, s ∉ Ioo (0 : ℝ) 1 → (θ, s) ∈ P := by
    intro θ s hs'
    left
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs'
    exact hs'
  have hΩc : ∀ x : M, f x = c → x ∈ D.regularFlowDomain c := by
    have hcIoo : c ∈ Ioo a b := ⟨by linarith [hcκ.1], by linarith [hcκ.2]⟩
    intro x hx
    refine ⟨hx ▸ hcIoo, fun s hs p hp hmem => ?_⟩
    rw [hx, sub_self, uIcc_self, mem_singleton_iff] at hs
    rw [hs, flow_zero] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    have hy' : morseNorm n y ≤ (D.chart p hp).r₀ := hy
    have hyball : y ∈ Metric.ball (0 : Fin n → ℝ) (D.chart p hp).R' :=
      mem_ball_of_morseNorm_lt (hy'.trans_lt (D.r₀_lt_R' p hp))
    have hcont : ContinuousAt (fun t : ℝ => f ((D.chart p hp).χ (t • y))) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => t • y) 1 :=
        (continuous_id.smul continuous_const).continuousAt
      have h2 : ContinuousAt (D.chart p hp).χ ((1 : ℝ) • y) := by
        rw [one_smul]; exact (D.chart p hp).χ.continuousAt ((D.chart p hp).hball hyball)
      exact hfc.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => t • y) h2 h1)
    have h1c : f ((D.chart p hp).χ ((1 : ℝ) • y)) = c := by rw [one_smul]; exact hx
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        f ((D.chart p hp).χ (t • y)) ∈ Ioo (c - κ) (c + κ) ∧ t ∈ Ioo 0 1 := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsLT one_pos)
      exact nhdsWithin_le_nhds (hcont.eventually
        (Ioo_mem_nhds
          (by change c - κ < f ((D.chart p hp).χ ((1 : ℝ) • y)); rw [h1c]; linarith)
          (by change f ((D.chart p hp).χ ((1 : ℝ) • y)) < c + κ; rw [h1c]; linarith)))
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    apply hU _ (Ioo_subset_Icc_self ht1) p hp
    refine ⟨t • y, ?_, rfl⟩
    change morseNorm n (t • y) < (D.chart p hp).r₀
    rw [ModelField.morseNorm_smul, abs_of_pos ht2.1]
    have hr₀ := (D.chart p hp).hr₀
    calc t * morseNorm n y ≤ t * (D.chart p hp).r₀ := mul_le_mul_of_nonneg_left hy' ht2.1.le
      _ < (D.chart p hp).r₀ := mul_lt_of_lt_one_left hr₀ ht2.2
  set Kc : Set (Fin 2 → ℝ) :=
    whitneyHalf ∩ {y | 3 * r / 8 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - 3 * r / 8) ^ 2} with hKc
  have hKc_cpt : IsCompact Kc :=
    hhalf_cpt.inter_right ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le hnrm continuous_const))
  have hKc4 : ∀ y ∈ Kc, y ∉ whitneyBand (r / 4) := by
    rintro y ⟨-, h1, h2⟩ ⟨-, h | h⟩
    · linarith
    · have ha : 0 < 1 - 3 * r / 8 := by linarith
      have hb : 1 - 3 * r / 8 < 1 - r / 4 := by linarith
      have : (1 - 3 * r / 8) ^ 2 < (1 - r / 4) ^ 2 := pow_lt_pow_left₀ hb ha.le two_ne_zero
      linarith
  set A : Set M := F '' Kc with hA
  have hA_closed : IsClosed A :=
    (hKc_cpt.image_of_continuousOn (hF.mono (fun y hy => hy.1))).isClosed
  set O' : Set (M × M) := (((f ⁻¹' {c})ᶜ ×ˢ univ) ∪ (univ ×ˢ D.regularFlowDomain c)) ∩
    ((Aᶜ ×ˢ univ) ∪ (univ ×ˢ (D.π c ⁻¹' O))) with hO'
  have hO'o : IsOpen O' := by
    refine IsOpen.inter (IsOpen.union ?_ ?_) (IsOpen.union ?_ ?_)
    · exact ((isClosed_singleton.preimage hfc).isOpen_compl).prod isOpen_univ
    · exact isOpen_univ.prod (D.isOpen_regularFlowDomain hfc c)
    · exact hA_closed.isOpen_compl.prod isOpen_univ
    · exact isOpen_univ.prod (hO.preimage (D.continuous_π hf c))
  have hdiag : ∀ x, (x, x) ∈ O' := by
    intro x
    refine ⟨?_, ?_⟩
    · by_cases hx : f x = c
      · exact Or.inr ⟨mem_univ _, hΩc x hx⟩
      · exact Or.inl ⟨hx, mem_univ _⟩
    · by_cases hx : x ∈ A
      · right
        refine ⟨mem_univ _, ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        change D.π c (F y) ∈ O
        rw [π_eq_self_of_level (hFc y hy.1)]
        exact hFO y hy.1 (hKc4 y hy)
      · exact Or.inl ⟨hx, mem_univ _⟩
  obtain ⟨F', hF'sm, -, hF'P, hF'O⟩ := IndexOnePartner.exists_smooth_approx hFamc hFamper
    (hU₁o.union hU₂o) hUper hFamsm hPc hPper hPU hPs hO'o hdiag
  have hFamE : ∀ y : Fin 2 → ℝ, |y 0| ≤ 2 → |y 1| < 3 → y ∈ K →
      Fam (y 0 / 8) ((y 1 + 4) / 8) = G y := by
    intro y h0 h1 hyK
    rw [abs_lt] at h1
    change G (ρ (h ((y 1 + 4) / 8) • Y (y 0 / 8, (y 1 + 4) / 8))) = G y
    rw [hh1 _ (by linarith [h1.1]) (by linarith [h1.2]), one_smul, hYe y h0, hρid y hyK]
  set ψ₁ : (Fin 2 → ℝ) → M := fun y => D.π c (F' (y 0 / 8) ((y 1 + 4) / 8)) with hψ₁
  set N' : Set (Fin 2 → ℝ) := Metric.thickening δ (whitneyBand (3 * r / 8)) with hN'
  have hN'V : N' ⊆ V₀ := fun y hy => hδV (Metric.thickening_subset_cthickening _ _ hy)
  have hψ₁ψ₀ : ∀ y ∈ N', ψ₁ y = ψ₀ y := by
    intro y hy
    have hy' := hN'V hy
    have hy0 : |y 0| ≤ 2 := hy'.2.1.le
    have hP' : (y 0 / 8, (y 1 + 4) / 8) ∈ P := by
      right
      change Y (y 0 / 8, (y 1 + 4) / 8) ∈ Pb
      rw [hYe y hy0]
      exact Metric.thickening_subset_cthickening _ _ hy
    change D.π c (F' (y 0 / 8) ((y 1 + 4) / 8)) = ψ₀ y
    rw [hF'P _ _ hP', hFamE y hy0 hy'.2.2 (hV₀K hy'), hGψ y hy'.1.1.2]
    exact π_eq_self_of_level (hψ₀c y hy'.1.1.1)
  have he : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : Fin 2 → ℝ => (y 0 / 8, (y 1 + 4) / 8)) := by
    refine ContDiff.contMDiff ?_
    exact ((contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 2)).div_const 8).prodMk
      (((contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 2)).add contDiff_const).div_const 8)
  refine ⟨univ, N', ψ₁, isOpen_univ, subset_univ _, ?_, ?_, Metric.isOpen_thickening, ?_, ?_,
    hψ₁ψ₀, ?_⟩
  · exact ((D.contMDiff_π hf c).comp (hF'sm.comp he)).contMDiffOn
  · intro y _
    rcases (hF'O (y 0 / 8) ((y 1 + 4) / 8)).1 with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (hFamlev _ _) h1
    · exact f_π hf hcIcc h2
  · exact (hband_mono (r / 4) (3 * r / 8) (by positivity) (by linarith)).trans
      (Metric.self_subset_thickening hδ _)
  · exact fun y hy => ⟨(hN'V hy).1.1.1, mem_univ _⟩
  · intro y hy hy4
    by_cases hyK : y ∈ Kc
    · obtain ⟨h0, h1, h2, -⟩ := hhalf1 y hy
      have hE : Fam (y 0 / 8) ((y 1 + 4) / 8) = F y := by
        rw [hFamE y (h2.trans (by norm_num)) (by rw [abs_lt]; constructor <;> linarith)
          (hHK hy), hGF y hy]
      rcases (hF'O (y 0 / 8) ((y 1 + 4) / 8)).2 with ⟨h3, -⟩ | ⟨-, h4⟩
      · exact absurd (hE ▸ mem_image_of_mem F hyK) h3
      · exact h4
    · have hyb : y ∈ whitneyBand (3 * r / 8) := by
        refine ⟨hy, ?_⟩
        by_contra hcon
        push Not at hcon
        exact hyK ⟨hy, hcon.1.le, hcon.2.le⟩
      rw [hψ₁ψ₀ y (Metric.self_subset_thickening hδ _ hyb),
        ← hFψ y (hband_mono _ (r / 2) (by positivity) (by linarith) hyb)]
      exact hFO y hy hy4

theorem exists_whitney_embedding (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) (h6 : 6 ≤ n) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n)
    {ε c : ℝ} (hv : D.sardValid ε p hq hp) (hc₁ : f p + ε < c) (hc₂ : c < f q - ε)
    {x₁ x₂ : M} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    {N : Set (Fin 2 → ℝ)} {ψ₀ : (Fin 2 → ℝ) → M} (hN : whitneyBand r ⊆ N)
    (hcol : D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀) {W₁ N' : Set (Fin 2 → ℝ)}
    {ψ₁ : (Fin 2 → ℝ) → M} (hW₁ : IsOpen W₁) (hHW₁ : whitneyHalf ⊆ W₁)
    (hψ₁ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ₁ W₁) (hψ₁c : ∀ y ∈ W₁, f (ψ₁ y) = c)
    (hN'o : IsOpen N') (hN' : whitneyBand (r / 4) ⊆ N') (hN'N : N' ⊆ N ∩ W₁)
    (hψ₁ψ₀ : ∀ y ∈ N', ψ₁ y = ψ₀ y)
    (havoidL : ℓ + 3 = n → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) →
      ψ₁ y ∉ D.leftSphere q hq ε c)
    (havoidR : ℓ = 2 → ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 4) →
      ψ₁ y ∉ D.rightSphere p hp ε c) :
    ∃ (W₂ N'' : Set (Fin 2 → ℝ)) (ψ : (Fin 2 → ℝ) → M), IsOpen W₂ ∧ whitneyHalf ⊆ W₂ ∧
      ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W₂ ∧ (∀ y ∈ W₂, f (ψ y) = c) ∧
      IsOpen N'' ∧ whitneyBand (r / 8) ⊆ N'' ∧ N'' ⊆ N ∩ W₂ ∧ (∀ y ∈ N'', ψ y = ψ₀ y) ∧
      (∀ y ∈ whitneyHalf, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y)) ∧
      InjOn ψ whitneyHalf ∧
      ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
        ψ y ∉ D.leftSphere q hq ε c ∧ ψ y ∉ D.rightSphere p hp ε c := by
  classical
  have _hNr : whitneyBand r ⊆ N := hN
  have hε : 0 < ε := hv.1
  have hRq : 2 * ε < (D.chart q hq).R ^ 2 := by
    have h1 := (D.hrm q hq).2
    have h2 := D.rm_pos q hq
    have h3 := hv.2.2.2.2.1
    nlinarith
  have hRp : 2 * ε < (D.chart p hp).R ^ 2 := by
    have h1 := (D.hrm p hp).2
    have h2 := D.rm_pos p hp
    have h3 := hv.2.2.2.1
    nlinarith
  set SL := D.leftSphere q hq ε c with hSL
  set SR := D.rightSphere p hp ε c with hSR
  have hSLc : IsClosed SL := (D.isCompact_leftSphere q hq hRq.le c).isClosed
  have hSRc : IsClosed SR := (D.isCompact_rightSphere p hp hRp.le c).isClosed
  have hnc : Continuous (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  have h1c : Continuous (fun y : Fin 2 → ℝ => y 1) := continuous_apply 1
  have hHcl : IsClosed whitneyHalf :=
    (isClosed_le hnc continuous_const).inter (isClosed_le continuous_const h1c)
  have hHc : IsCompact whitneyHalf := by
    refine Metric.isCompact_of_isClosed_isBounded hHcl
      ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_)
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    have h0 := sq_nonneg (y 0)
    have h1 := sq_nonneg (y 1)
    have hy1 := hy.1
    rw [Fin.forall_fin_two, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨(sq_le_one_iff_abs_le_one _).1 (by linarith),
      (sq_le_one_iff_abs_le_one _).1 (by linarith)⟩
  have hBcl : ∀ s : ℝ, IsClosed (whitneyBand s) := by
    intro s
    exact hHcl.inter ((isClosed_le h1c continuous_const).union (isClosed_le continuous_const hnc))
  have hBH : ∀ s : ℝ, whitneyBand s ⊆ whitneyHalf := fun s y hy => hy.1
  set Q : Set (Fin 2 → ℝ) := whitneyBand (r / 4) with hQdef
  set K : Set (Fin 2 → ℝ) :=
    whitneyHalf ∩ {y | r / 4 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - r / 4) ^ 2} with hKdef
  set U : Set (Fin 2 → ℝ) :=
    W₁ ∩ {y | r / 6 < y 1 ∧ y 0 ^ 2 + y 1 ^ 2 < (1 - r / 6) ^ 2} with hUdef
  have hQc : IsCompact Q := hHc.of_isClosed_subset (hBcl _) (hBH _)
  have hKcl : IsClosed K :=
    hHcl.inter ((isClosed_le continuous_const h1c).inter (isClosed_le hnc continuous_const))
  have hKc : IsCompact K := hHc.of_isClosed_subset hKcl inter_subset_left
  have hUo : IsOpen U :=
    hW₁.inter ((isOpen_lt continuous_const h1c).inter (isOpen_lt hnc continuous_const))
  have hKU : K ⊆ U := by
    rintro y ⟨hyH, hy1, hy2⟩
    refine ⟨hHW₁ hyH, by linarith, ?_⟩
    have : (1 - r / 4) ^ 2 < (1 - r / 6) ^ 2 := by nlinarith
    linarith
  have hUW : U ⊆ W₁ := inter_subset_left
  have hHQK : whitneyHalf ⊆ Q ∪ K := by
    intro y hy
    by_cases h : y 1 ≤ r / 4 ∨ (1 - r / 4) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2
    · exact Or.inl ⟨hy, h⟩
    · rw [not_or, not_le, not_le] at h
      exact Or.inr ⟨hy, h.1.le, h.2.le⟩
  have hQW : Q ⊆ W₁ := fun y hy => hHW₁ hy.1
  have hemb : isInjImmersionOn I ψ₁ Q := by
    refine ⟨fun y hy => ?_, fun y hy y' hy' hyy => ?_⟩
    · have hyN' : y ∈ N' := hN' hy
      have hev : ψ₁ =ᶠ[𝓝 y] ψ₀ :=
        Filter.eventually_of_mem (hN'o.mem_nhds hyN') fun z hz => hψ₁ψ₀ z hz
      rw [hev.mfderiv_eq]
      exact (tangentSpaceCast I (ψ₀ y) (ψ₁ y)).injective.comp
        (hcol.immersion y (hN'N hyN').1)
    · have h1 := hψ₁ψ₀ y (hN' hy)
      have h2 := hψ₁ψ₀ y' (hN' hy')
      exact hcol.inj (hN'N (hN' hy)).1 (hN'N (hN' hy')).1 (by rw [← h1, ← h2, hyy])
  set T : Set M := (if ℓ + 4 ≤ n then SL else ∅) ∪ (if 3 ≤ ℓ then SR else ∅) with hTdef
  have hTc : IsClosed T := by
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact hSLc
      · exact isClosed_empty
    · split_ifs
      · exact hSRc
      · exact isClosed_empty
  have hthinL : IndexOnePartner.isThin I ℓ SL := by
    have h := D.isThin_leftSphere q hq hε hRq c
    rw [hkq, Nat.add_sub_cancel] at h
    exact h
  have hthinR : IndexOnePartner.isThin I (n - ℓ - 1) SR := by
    have h := D.isThin_rightSphere p hp hε hRp c
    rw [hkp] at h
    exact h
  have hthin0 : ∀ d : ℕ, IndexOnePartner.isThin I d (∅ : Set M) := by
    intro d
    refine ⟨Empty, inferInstance, fun _ => ∅, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, ?_⟩
    exact empty_subset _
  have hT : IndexOnePartner.isThin I (n - 4) T := by
    have hA : IndexOnePartner.isThin I (n - 4) (if ℓ + 4 ≤ n then SL else ∅) := by
      split_ifs with h
      · have := IndexOnePartner.isThin_union_of_le (d := n - 4) (by omega) (by omega)
          hthinL hthinL
        rwa [union_self] at this
      · exact hthin0 _
    have hB : IndexOnePartner.isThin I (n - 4) (if 3 ≤ ℓ then SR else ∅) := by
      split_ifs with h
      · have := IndexOnePartner.isThin_union_of_le (d := n - 4) (by omega) (by omega)
          hthinR hthinR
        rwa [union_self] at this
      · exact hthin0 _
    exact IndexOnePartner.isThin_union_of_le le_rfl le_rfl hA hB
  have hd : n - 4 + 3 < n := by omega
  set S₂ : Set M := (if ℓ + 3 = n then SL else ∅) ∪ (if ℓ = 2 then SR else ∅) with hS₂def
  have hS₂c : IsClosed S₂ := by
    refine IsClosed.union ?_ ?_
    · split_ifs
      · exact hSLc
      · exact isClosed_empty
    · split_ifs
      · exact hSRc
      · exact isClosed_empty
  have hS₂sub : S₂ ⊆ SL ∪ SR := by
    refine union_subset_union ?_ ?_
    · split_ifs
      · exact subset_rfl
      · exact empty_subset _
    · split_ifs
      · exact subset_rfl
      · exact empty_subset _
  set K₂ : Set (Fin 2 → ℝ) :=
    whitneyHalf ∩ {y | r / 8 ≤ y 1 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ (1 - r / 8) ^ 2} with hK₂def
  have hK₂cl : IsClosed K₂ :=
    hHcl.inter ((isClosed_le continuous_const h1c).inter (isClosed_le hnc continuous_const))
  set Kb : Set (Fin 2 → ℝ) := K₂ ∩ whitneyBand (r / 4) with hKbdef
  have hKbcl : IsClosed Kb := hK₂cl.inter (hBcl _)
  set 𝒪 : Set ((Fin 2 → ℝ) × M) :=
    {z | z.1 ∈ K₂ → z.2 ∉ S₂} ∩ {z | z.1 ∈ Kb → z.2 ∉ SL ∪ SR} with h𝒪def
  have h𝒪 : IsOpen 𝒪 := by
    have e1 : {z : (Fin 2 → ℝ) × M | z.1 ∈ K₂ → z.2 ∉ S₂} = (K₂ ×ˢ S₂)ᶜ := by
      ext z
      simp [mem_prod]
    have e2 : {z : (Fin 2 → ℝ) × M | z.1 ∈ Kb → z.2 ∉ SL ∪ SR} = (Kb ×ˢ (SL ∪ SR))ᶜ := by
      ext z
      exact ⟨fun h hz => h hz.1 hz.2, fun h h1 h2 => h ⟨h1, h2⟩⟩
    rw [h𝒪def, e1, e2]
    exact (hK₂cl.prod hS₂c).isOpen_compl.inter (hKbcl.prod (hSLc.union hSRc)).isOpen_compl
  have hKb_avoid : ∀ y ∈ Kb, ψ₁ y ∉ SL ∪ SR := by
    rintro y ⟨⟨hyH, hy1, hy2⟩, hyB⟩
    have hyN' : y ∈ N' := hN' hyB
    have hyN : y ∈ N := (hN'N hyN').1
    rw [hψ₁ψ₀ y hyN']
    rintro (hL | hR)
    · have := (hcol.memA y hyN).1 hL
      linarith
    · have := (hcol.memB y hyN).1 hR
      have : (1 - r / 8) ^ 2 < 1 := by nlinarith
      linarith
  have hgraph : ∀ y ∈ W₁, (y, ψ₁ y) ∈ 𝒪 := by
    intro y _
    refine ⟨fun hyK₂ => ?_, fun hyKb => hKb_avoid y hyKb⟩
    by_cases hyB : y ∈ whitneyBand (r / 4)
    · exact fun h => hKb_avoid y ⟨hyK₂, hyB⟩ (hS₂sub h)
    · rintro (hL | hR)
      · split_ifs at hL with h
        · exact havoidL h y hyK₂.1 hyB hL
        · exact hL
      · split_ifs at hR with h
        · exact havoidR h y hyK₂.1 hyB hR
        · exact hR
  have hreg : ∀ y ∈ W₁, ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f (ψ₁ y) := by
    intro y hy hcr
    have hfy : f (ψ₁ y) = c := hψ₁c y hy
    have hpI := D.f_mem_Ioo p hp
    have hqI := D.f_mem_Ioo q hq
    have hstrip : ψ₁ y ∈ f ⁻¹' Icc a b := by
      change f (ψ₁ y) ∈ Icc a b
      rw [hfy]
      exact ⟨by linarith [hpI.1], by linarith [hqI.2]⟩
    have hball : ∀ x hx, ψ₁ y ∉ (D.chart x hx).χ '' {z | morseNorm n z < (D.chart x hx).r₀} := by
      intro x hx
      exact hv.2.2.2.2.2.2 (ψ₁ y) (by rw [hfy]; exact ⟨hc₁.le, hc₂.le⟩) x hx
    have h1 := D.unit (ψ₁ y) hstrip hball
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hcr
    rw [hcr] at h1
    simp at h1
  obtain ⟨ψ, hψs, hψc, hψU, hψ𝒪, hψQK, hψT⟩ :=
    exists_whitney_generic_position h6 hf hW₁ hψ₁ hψ₁c hreg hQc hQW hemb hKc hUo hKU hUW hTc hT hd
      h𝒪 hgraph
  refine ⟨W₁, N' ∩ {y | y 1 < r / 6 ∨ (1 - r / 6) ^ 2 < y 0 ^ 2 + y 1 ^ 2}, ψ, hW₁, hHW₁, hψs,
    hψc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hN'o.inter ((isOpen_lt h1c continuous_const).union (isOpen_lt continuous_const hnc))
  · rintro y ⟨hyH, hy⟩
    have h48 : (1 - r / 4) ^ 2 ≤ (1 - r / 8) ^ 2 := by nlinarith
    have h68 : (1 - r / 6) ^ 2 < (1 - r / 8) ^ 2 := by nlinarith
    refine ⟨hN' ⟨hyH, ?_⟩, ?_⟩
    · rcases hy with hy | hy
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases hy with hy | hy
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
  · rintro y ⟨hy, _⟩
    exact hN'N hy
  · rintro y ⟨hy, hy'⟩
    have hyU : y ∉ U := by
      rintro ⟨_, h1, h2⟩
      rcases hy' with h | h <;> linarith
    rw [hψU y hyU, hψ₁ψ₀ y hy]
  · intro y hy
    exact hψQK.1 y (hHQK hy)
  · exact hψQK.2.mono hHQK
  · intro y hyH hyB
    have hyB' : ¬ (y 1 ≤ r / 8 ∨ (1 - r / 8) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2) := fun h => hyB ⟨hyH, h⟩
    rw [not_or, not_le, not_le] at hyB'
    have hyK₂ : y ∈ K₂ := ⟨hyH, hyB'.1.le, hyB'.2.le⟩
    have hg := hψ𝒪 y (hHW₁ hyH)
    by_cases hy4 : y ∈ whitneyBand (r / 4)
    · have := hg.2 ⟨hyK₂, hy4⟩
      exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
    · have hy4' : ¬ (y 1 ≤ r / 4 ∨ (1 - r / 4) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2) :=
        fun h => hy4 ⟨hyH, h⟩
      rw [not_or, not_le, not_le] at hy4'
      have hyK : y ∈ K := ⟨hyH, hy4'.1.le, hy4'.2.le⟩
      have hnT := hψT y hyK
      have hnS₂ := hg.1 hyK₂
      refine ⟨fun hL => ?_, fun hR => ?_⟩
      · by_cases h : ℓ + 4 ≤ n
        · exact hnT (Or.inl (by simpa [h] using hL))
        · have h' : ℓ + 3 = n := by omega
          exact hnS₂ (Or.inl (by simpa [h'] using hL))
      · by_cases h : 3 ≤ ℓ
        · exact hnT (Or.inr (by simpa [h] using hR))
        · have h' : ℓ = 2 := by omega
          exact hnS₂ (Or.inr (by simpa [h'] using hR))

theorem whitneyDisc_of_embedding (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (D : GradientLikeStrip I f a b crit)
    {p q : M} (hp : p ∈ crit) (hq : q ∈ crit) {ε c : ℝ} (hv : D.sardValid ε p hq hp)
    {x₁ x₂ : M} {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) {N : Set (Fin 2 → ℝ)}
    {ψ₀ : (Fin 2 → ℝ) → M} (hN : whitneyBand r ⊆ N)
    (hcol : D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ₀) {W₂ N'' : Set (Fin 2 → ℝ)}
    {ψ : (Fin 2 → ℝ) → M} (hW₂ : IsOpen W₂) (hHW₂ : whitneyHalf ⊆ W₂)
    (hψ : ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) I ∞ ψ W₂) (hψc : ∀ y ∈ W₂, f (ψ y) = c)
    (hN''o : IsOpen N'') (hN'' : whitneyBand (r / 8) ⊆ N'') (hN''N : N'' ⊆ N ∩ W₂)
    (hψψ₀ : ∀ y ∈ N'', ψ y = ψ₀ y)
    (himm : ∀ y ∈ whitneyHalf, Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℝ) I ψ y))
    (hinj : InjOn ψ whitneyHalf)
    (havoid : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
      ψ y ∉ D.leftSphere q hq ε c ∧ ψ y ∉ D.rightSphere p hp ε c) :
    Nonempty (D.WhitneyDisc c hp hq ε x₁ x₂) := by
  classical
  have _hf := hf
  have _hv := hv
  have _hN := hN
  have _hW₂ := hW₂
  set K : Set (Fin 2 → ℝ) := whitneyHalf \ N'' with hKdef
  have hHc : IsCompact whitneyHalf := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      have h2 : IsClosed {y : Fin 2 → ℝ | 0 ≤ y 1} := isClosed_le continuous_const (by fun_prop)
      exact h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
      intro y hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i
      · simp only [Fin.zero_eta]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      · simp only [Fin.mk_one]
        constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  have hKc : IsCompact K := hHc.diff hN''o
  have hψcont : ContinuousOn ψ W₂ := hψ.continuousOn
  have hψKc : IsClosed (ψ '' K) :=
    (hKc.image_of_continuousOn (hψcont.mono (fun y hy => hHW₂ hy.1))).isClosed
  have hoff : ∀ y ∈ whitneyHalf, y ∉ whitneyBand (r / 8) →
      y 0 ^ 2 + y 1 ^ 2 < 1 ∧ 0 < y 1 := by
    intro y hy hyb
    have h' : ¬ (y 1 ≤ r / 8 ∨ (1 - r / 8) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2) := fun h => hyb ⟨hy, h⟩
    simp only [not_or, not_le] at h'
    obtain ⟨ha, hb⟩ := h'
    refine ⟨?_, by linarith⟩
    have : (1 - r / 8) ^ 2 ≤ 1 := by nlinarith
    linarith
  set A : Set (Fin 2 → ℝ) := N'' ∩ ψ ⁻¹' (ψ '' K)ᶜ with hAdef
  set B : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < 1 ∧ 0 < y 1} with hBdef
  have hAo : IsOpen A :=
    (hψcont.mono (fun y hy => (hN''N hy).2)).isOpen_inter_preimage hN''o hψKc.isOpen_compl
  have hBo : IsOpen B := by
    have h1 : IsOpen {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {y : Fin 2 → ℝ | 0 < y 1} := isOpen_lt continuous_const (by fun_prop)
    exact h1.inter h2
  have hBH : B ⊆ whitneyHalf := fun y hy => ⟨hy.1.le, hy.2.le⟩
  have hAN : A ⊆ N'' := fun y hy => hy.1
  set W : Set (Fin 2 → ℝ) := A ∪ B with hWdef
  have hWo : IsOpen W := hAo.union hBo
  have hHW : whitneyHalf ⊆ W := by
    intro y hy
    by_cases hyN : y ∈ N''
    · left
      refine ⟨hyN, ?_⟩
      rintro ⟨y', hy'K, hyy'⟩
      have : y' = y := hinj hy'K.1 hy hyy'
      exact hy'K.2 (this ▸ hyN)
    · right
      exact hoff y hy (fun hb => hyN (hN'' hb))
  have hWW₂ : W ⊆ W₂ := by
    rintro y (hy | hy)
    · exact (hN''N hy.1).2
    · exact hHW₂ (hBH hy)
  have hWoff : ∀ y ∈ W, y ∉ N'' → y ∈ B := by
    rintro y (hy | hy) hyN
    · exact absurd hy.1 hyN
    · exact hy
  have hWoffBand : ∀ y ∈ W, y ∉ N'' → y ∉ whitneyBand (r / 8) :=
    fun y _ hyN hb => hyN (hN'' hb)
  have hev : ∀ y ∈ N'', ψ =ᶠ[𝓝 y] ψ₀ := fun y hy =>
    Filter.eventually_of_mem (hN''o.mem_nhds hy) hψψ₀
  have hcorner : ∀ σ : ℝ, σ ^ 2 = 1 → ψ ![σ, 0] = ψ₀ ![σ, 0] := by
    intro σ hσ
    apply hψψ₀
    apply hN''
    refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
    · simp [hσ]
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity
  refine ⟨{
    W := W
    isOpen_W := hWo
    half_subset := hHW
    ψ := ψ
    smooth := hψ.mono hWW₂
    immersion := ?_
    inj := ?_
    level := fun y hy => hψc y (hWW₂ hy)
    memA := ?_
    memB := ?_
    transA := ?_
    transB := ?_
    corner₁ := ?_
    corner₂ := ?_ }⟩
  · intro y hy
    by_cases hyN : y ∈ N''
    · have hEq := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Fin 2 → ℝ)) (I' := I) (hev y hyN)
      intro u v huv
      rw [hEq] at huv
      exact hcol.immersion y (hN''N hyN).1 huv
    · exact himm y (hBH (hWoff y hy hyN))
  · intro y hy y' hy' hyy'
    by_cases hyH : y ∈ whitneyHalf
    · by_cases hy'H : y' ∈ whitneyHalf
      · exact hinj hyH hy'H hyy'
      · have hy'N : y' ∈ N'' := by
          by_contra hy'N
          exact hy'H (hBH (hWoff y' hy' hy'N))
        by_cases hyN : y ∈ N''
        · have := hcol.inj (hN''N hyN).1 (hN''N hy'N).1
            (by rw [← hψψ₀ y hyN, ← hψψ₀ y' hy'N]; exact hyy')
          exact this
        · rcases hy' with hy'A | hy'B
          · exact absurd ⟨y, ⟨hyH, hyN⟩, hyy'⟩ hy'A.2
          · exact absurd (hBH hy'B) hy'H
    · have hyN : y ∈ N'' := by
        by_contra hyN
        exact hyH (hBH (hWoff y hy hyN))
      by_cases hy'N : y' ∈ N''
      · exact hcol.inj (hN''N hyN).1 (hN''N hy'N).1
          (by rw [← hψψ₀ y hyN, ← hψψ₀ y' hy'N]; exact hyy')
      · have hy'H : y' ∈ whitneyHalf := hBH (hWoff y' hy' hy'N)
        rcases hy with hyA | hyB
        · exact absurd ⟨y', ⟨hy'H, hy'N⟩, hyy'.symm⟩ hyA.2
        · exact absurd (hBH hyB) hyH
  · intro y hy
    by_cases hyN : y ∈ N''
    · rw [hψψ₀ y hyN]
      exact hcol.memA y (hN''N hyN).1
    · have hyB := hWoff y hy hyN
      have hav := havoid y (hBH hyB) (hWoffBand y hy hyN)
      constructor
      · intro h; exact absurd h hav.1
      · intro h; exact absurd h (ne_of_gt hyB.2)
  · intro y hy
    by_cases hyN : y ∈ N''
    · rw [hψψ₀ y hyN]
      exact hcol.memB y (hN''N hyN).1
    · have hyB := hWoff y hy hyN
      have hav := havoid y (hBH hyB) (hWoffBand y hy hyN)
      constructor
      · intro h; exact absurd h hav.2
      · intro h; exact absurd h (ne_of_lt hyB.1)
  · intro y hy hy1
    have hyN : y ∈ N'' := by
      by_contra hyN
      have := (hWoff y hy hyN).2
      linarith
    have hEq : (fun y => D.leftCoord q hq ε (ψ y)) =ᶠ[𝓝 y]
        (fun y => D.leftCoord q hq ε (ψ₀ y)) :=
      (hev y hyN).mono (fun z hz => by simp only [hz])
    rw [hEq.fderiv_eq]
    exact hcol.transA y (hN''N hyN).1 hy1
  · intro y hy hy1
    have hyN : y ∈ N'' := by
      by_contra hyN
      have := (hWoff y hy hyN).1
      linarith
    have hEq : (fun y => D.rightCoord p hp ε (ψ y)) =ᶠ[𝓝 y]
        (fun y => D.rightCoord p hp ε (ψ₀ y)) :=
      (hev y hyN).mono (fun z hz => by simp only [hz])
    rw [hEq.fderiv_eq]
    exact hcol.transB y (hN''N hyN).1 hy1
  · rw [hcorner (-1) (by norm_num)]
    exact hcol.corner₁
  · rw [hcorner 1 (by norm_num)]
    exact hcol.corner₂

end GradientLikeStrip

end

end DifferentialGeometry.Topology
