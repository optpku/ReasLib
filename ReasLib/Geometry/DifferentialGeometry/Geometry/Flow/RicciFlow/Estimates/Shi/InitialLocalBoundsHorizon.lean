/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialLocalBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.ConstantMonotonicity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.BernsteinMaximum
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.HigherDerivativeReaction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open Set Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

universe u

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
theorem exists_uniform_curvature_derivative_bound_of_bounded_horizon_fixedCutoffs
    (N : ℕ) (T : ℝ) (eps : Fin N → ℝ) (A : ℕ → ℝ)
    (hA : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ A j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X], ∀ (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := X) D), ∀ θ : ℝ, 0 < θ → θ ≤ T → IsSolutionOn S →
      Ioc 0 θ ⊆ D.regular →
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      ∀ (Ω : ℕ → Set X) (fc : ∀ k : Fin N, ShiFixedCutoff (flowG S) θ (eps k)),
      (∀ k, k < N → Ω (k + 1) ⊆ Ω k) →
      (∀ k : Fin N, (fc k).support ⊆ Ω k.val) →
      (∀ k : Fin N, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω (k.val + 1), (fc k).chi t x = 1) →
      (∀ t ∈ Icc 0 θ, ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S 0 t x ≤ 1) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S k 0 x ≤ A k) →
      ∀ k ≤ N, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω N,
        nablaKRm04NormSqIntrinsic S k t x ≤ B := by
  classical
  let Good := fun (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X] (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := X) D) (θ : ℝ)
      (Ω : ℕ → Set X) (fc : ∀ k : Fin N, ShiFixedCutoff (flowG S) θ (eps k)) =>
    IsSolutionOn S ∧ Ioc 0 θ ⊆ D.regular ∧
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ k, k < N → Ω (k + 1) ⊆ Ω k) ∧
      (∀ k : Fin N, (fc k).support ⊆ Ω k.val) ∧
      (∀ k : Fin N, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω (k.val + 1), (fc k).chi t x = 1) ∧
      (∀ t ∈ Icc 0 θ, ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S 0 t x ≤ 1) ∧
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S k 0 x ≤ A k)
  have hb : ∀ m : ℕ, m ≤ N → ∃ B : ℝ, 1 ≤ B ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X], ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := X) D)
        (θ : ℝ) (Ω : ℕ → Set X) (fc : ∀ k : Fin N, ShiFixedCutoff (flowG S) θ (eps k)),
      0 < θ → θ ≤ T → Good X D S θ Ω fc → ∀ k ≤ m, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω m,
        (t + 1) ^ k * nablaKRm04NormSqIntrinsic S k t x ≤ B ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, le_rfl, ?_⟩
      intro X _ _ _ _ D S θ Ω fc hθ hθT h k hk t ht x hx
      have he : k = 0 := by omega
      subst k
      simpa only [pow_zero, one_mul, one_pow] using h.2.2.2.2.2.2.1 t ht x hx
    | succ m ih =>
      intro hm
      obtain ⟨B, hB, hbound⟩ := ih (by omega)
      let step := max ((shiHigherShift B + B ^ 2) * A (m+1))
        (bernsteinMaximumBound (shiHigherBernsteinCoeff B)
          (shiHigherBernsteinConst (Module.finrank ℝ E) m (T+1) B) (eps ⟨m, by omega⟩) (T+1)) /
          shiHigherShift B
      have hstep0 : 0 ≤ step := div_nonneg
        ((zero_le_one.trans (one_le_bernsteinMaximumBound _ _ _ _)).trans (le_max_right _ _))
        (shiHigherShift_pos B).le
      refine ⟨max B (Real.sqrt step), hB.trans (le_max_left _ _), ?_⟩
      intro X _ _ _ _ D S θ Ω fc hθ hθT h k hk t ht x hx
      obtain ⟨hS, hreg, hgram, hnest, hsupp, hone, hu0, hinit⟩ := h
      have hΩ0 : ∀ r, r ≤ N → Ω r ⊆ Ω 0 := by
        intro r
        induction r with
        | zero => exact fun _ => Subset.rfl
        | succ r ih => exact fun hr => (hnest r (by omega)).trans (ih (by omega))
      have hprev : ∀ j ≤ m, ∀ s ∈ Icc 0 θ, ∀ y ∈ Ω m,
          (s+1)^j * nablaKRm04NormSqIntrinsic S j s y ≤ B^2 :=
        hbound X D S θ Ω fc hθ hθT ⟨hS, hreg, hgram, hnest, hsupp, hone, hu0, hinit⟩
      by_cases hkm : k ≤ m
      · exact (hprev k hkm t ht x (hnest m (by omega) hx)).trans
          (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_left _ _) 2)
      · have he : k = m+1 := by omega
        subst k
        have hlocal := Internal.shifted_tpow_curvature_derivative_bound_of_fixedCutoff S hS hθ
          (η := 1) zero_lt_one hB m (fc ⟨m, by omega⟩) hreg hgram (hsupp ⟨m, by omega⟩)
          (hone ⟨m, by omega⟩)
          (fun s hs y hy => hu0 s hs y (hΩ0 m (by omega) hy))
          (fun j _ hj => hprev j hj)
          (fun y hy => by
            simpa only [one_pow, one_mul] using
              (hinit (m+1) (by omega) hm y (hΩ0 m (by omega) hy)))
          (hA (m+1) (by omega) hm)
        have hnumeric :
            bernsteinMaximumBound (shiHigherBernsteinCoeff B)
              (shiHigherBernsteinConst (Module.finrank ℝ E) m (θ + 1) B)
              (eps ⟨m, by omega⟩) (θ + 1) ≤
            bernsteinMaximumBound (shiHigherBernsteinCoeff B)
              (shiHigherBernsteinConst (Module.finrank ℝ E) m (T + 1) B)
              (eps ⟨m, by omega⟩) (T + 1) := by
          apply bernsteinMaximumBound_mono (shiHigherBernsteinCoeff_pos B)
            ((shiHigherBernsteinConst_mono_time _ _ B (zero_le_one.trans hB))
              (show θ+1 ∈ Ici 0 by change 0 ≤ θ+1; linarith)
              (show T + 1 ∈ Ici 0 by change 0 ≤ T + 1; linarith)
              (by linarith))
            (by positivity) (by linarith)
            (fc ⟨m,by omega⟩).err_nonneg le_rfl
        have hval : (t+1)^(m+1) * nablaKRm04NormSqIntrinsic S (m+1) t x ≤ step :=
          (hlocal t ht x hx).trans
            (div_le_div_of_nonneg_right (max_le_max le_rfl hnumeric) (shiHigherShift_pos B).le)
        have hsqrt : step ≤ (max B (Real.sqrt step))^2 := by
          have hh := pow_le_pow_left₀ (Real.sqrt_nonneg step)
            (le_max_right B (Real.sqrt step)) 2
          rwa [Real.sq_sqrt hstep0] at hh
        exact hval.trans hsqrt
  obtain ⟨B, hB, hbound⟩ := hb N le_rfl
  refine ⟨B^2, by nlinarith, ?_⟩
  intro X _ _ _ _ D S θ hθ hθT hS hreg hgram Ω fc hnest hsupp hone hu0 hinit k hk t ht x hx
  have hh := hbound X D S θ Ω fc hθ hθT
    ⟨hS, hreg, hgram, hnest, hsupp, hone, hu0, hinit⟩ k hk t ht x hx
  have hw : 1 ≤ (t+1)^k := one_le_pow₀ (by linarith [ht.1])
  exact (le_mul_of_one_le_left (nablaKRm04NormSqIntrinsic_nonneg S k t x) hw).trans hh

end DifferentialGeometry.PDE.RicciFlow
