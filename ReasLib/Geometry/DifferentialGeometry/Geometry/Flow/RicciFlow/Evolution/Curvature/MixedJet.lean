/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {D : RealTimeInterval}

theorem ricciEndAt_metricRicciAt_eq_ricciSharp
    (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) :
    ricciEndAt (I := I) g (metricRicciAt (I := I) g x) w = ricciSharp (I := I) g x w := by
  refine Geometry.Connection.SmoothRiemannianMetric.eq_of_inner_eq g (fun z => ?_)
  rw [ricciEnd_inner (I := I) g (metricRicciAt (I := I) g x) w z,
    metricRicciAt_apply_eq_ricciTensor (I := I) g x w z,
    inner_ricciSharp (I := I) g x w z]

/-- Mixed derivatives in the order native to the curvature tensor. -/
def mixedCurvatureTensor (S : SolutionOn (I := I) (M := M) D) (p q : ℕ) (t : ℝ) (x : M) :
    Tensor0SSpace (4 + p) I x :=
  (metricTimeDerivWithin S.base.metric D.carrier)^[q] (fun u => nablaKRm04Field S u p x) t

def mixedCurvatureNorm (S : SolutionOn (I := I) (M := M) D) (p q : ℕ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := I) (S.base.metric t) x (4 + p) (mixedCurvatureTensor S p q t x))

@[simp] theorem mixedCurvatureTensor_zero
    (S : SolutionOn (I := I) (M := M) D) (p : ℕ) (t : ℝ) (x : M) :
    mixedCurvatureTensor S p 0 t x = nablaKRm04Field S t p x := rfl

theorem mixedCurvatureTensor_succ (S : SolutionOn (I := I) (M := M) D)
    (p q : ℕ) (t : ℝ) (x : M) :
    mixedCurvatureTensor S p (q + 1) t x =
      metricTimeDerivWithin S.base.metric D.carrier
        (fun u => mixedCurvatureTensor S p q u x) t := by
  simp only [mixedCurvatureTensor, Function.iterate_succ_apply']

theorem mixedCurvatureTensor_succ_apply (S : SolutionOn (I := I) (M := M) D)
    (a b : ℕ) (t : ℝ) (x : M) (v : Fin (4 + a) → TangentSpace I x) :
    mixedCurvatureTensor S a (b + 1) t x v =
      derivWithin (fun s : ℝ => mixedCurvatureTensor S a b s x) D.carrier t v +
        ∑ j : Fin (4 + a), mixedCurvatureTensor S a b t x
          (Function.update v j (ricciSharp (I := I) (S.base.metric t) x (v j))) := by
  simp only [mixedCurvatureTensor_succ, metricTimeDerivWithin,
    Tensor0SSpace.add_apply, covariantEndomorphismAction0S_apply]

/-- A tower with the derivative slots counted first, characterized by its spatial
base and the one-sided metric time derivative of its scalar evaluations. -/
structure MixedCurvatureJet (S : SolutionOn (I := I) (M := M) D) where
  value : ∀ a : ℕ, ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) (a + 4)
  spatial : ∀ a t, value a 0 t = curvCovDeriv (I := I) (S.base.metric t) a
  time : ∀ a b t, t ∈ D.carrier → ∀ x (v : Fin (a + 4) → TangentSpace I x),
    value a (b + 1) t x v = derivWithin (fun s => value a b s x v) (D.carrier ∩ Set.Iic t) t +
      ∑ j : Fin (a + 4), value a b t x (Function.update v j
        (ricciEndAt (S.base.metric t) (metricRicciAt (S.base.metric t) x) (v j)))

def MixedCurvatureJet.norm {S : SolutionOn (I := I) (M := M) D}
    (J : MixedCurvatureJet S) (a b : ℕ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := I) (S.base.metric t) x (a + 4) (J.value a b t x))

/-- Recover the actual tensor, with the canonical slot identification. The comparison
works on any subset stable under taking nearby times from the left. -/
theorem MixedCurvatureJet.value_apply
    {S : SolutionOn (I := I) (M := M) D} (J : MixedCurvatureJet S)
    (a : ℕ) (x : M) {U : Set ℝ} (hU : U ⊆ D.carrier)
    (hleft : ∀ t ∈ U, U ∈ 𝓝[D.carrier ∩ Iic t] t)
    (hdiff : ∀ q : ℕ, ∀ t ∈ U, DifferentiableWithinAt ℝ
      (fun u => mixedCurvatureTensor S a q u x) D.carrier t)
    (hint : ∀ t ∈ U, UniqueDiffWithinAt ℝ (D.carrier ∩ Iic t) t)
    (b : ℕ) {t : ℝ} (ht : t ∈ U) (v : Fin (a + 4) → TangentSpace I x) :
    J.value a b t x v =
      mixedCurvatureTensor S a b t x (v ∘ finCongr (Nat.add_comm 4 a)) := by
  induction b generalizing t v with
  | zero =>
      rw [J.spatial, curvCovDeriv_eq_iterCov, Tensor0SField.domDomCongr_apply,
        mixedCurvatureTensor_zero, nablaKRm_eq_iterCov]
      rfl
  | succ b ih =>
      rw [J.time a b t (hU ht), mixedCurvatureTensor_succ]
      simp_rw [ricciEndAt_metricRicciAt_eq_ricciSharp]
      symm
      exact metricTimeDerivWithin_apply_reindex S.base.metric (B := fun u => J.value a b u x)
        (hdiff b t ht) (hint t ht) ⟨hU ht, show t ≤ t from le_rfl⟩ inter_subset_left
        (finCongr (Nat.add_comm 4 a)) (Filter.eventually_of_mem (hleft t ht) fun _ hs => ih hs) v

theorem MixedCurvatureJet.norm_eq
    {S : SolutionOn (I := I) (M := M) D} (J : MixedCurvatureJet S)
    (a : ℕ) (x : M) {U : Set ℝ} (hU : U ⊆ D.carrier)
    (hleft : ∀ t ∈ U, U ∈ 𝓝[D.carrier ∩ Iic t] t)
    (hdiff : ∀ q : ℕ, ∀ t ∈ U, DifferentiableWithinAt ℝ
      (fun u => mixedCurvatureTensor S a q u x) D.carrier t)
    (hint : ∀ t ∈ U, UniqueDiffWithinAt ℝ (D.carrier ∩ Iic t) t)
    (b : ℕ) {t : ℝ} (ht : t ∈ U) :
    J.norm a b t x = mixedCurvatureNorm S a b t x := by
  have hfiber : J.value a b t x = (mixedCurvatureTensor S a b t x).domDomCongr
      (finCongr (Nat.add_comm 4 a)) :=
    ContinuousMultilinearMap.ext fun v => J.value_apply a x hU hleft hdiff hint b ht v
  rw [MixedCurvatureJet.norm, hfiber, normSq0S_domDomCongr]
  rfl

end DifferentialGeometry.PDE.RicciFlow

end
