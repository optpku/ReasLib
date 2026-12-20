/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.PartialDeriv.MixedTimeSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_deriv_time_comm {G : ℝ → E → F} (t : ℝ) (x : E)
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    fderiv ℝ (fun y => deriv (fun s => G s y) t) x
      = deriv (fun s => fderiv ℝ (fun y => G s y) x) t := by
  exact (ReasLib.TimeSpace.hasDerivAt_fderiv_right (G := Function.uncurry G)
    (t := t) (x := x) (hG.contDiffAt.of_le (by simp))).deriv.symm

theorem fderiv_deriv_hasDerivAt_comm (Φ : ℝ × E → ℝ) (s₀ : ℝ) (y₀ : E) (v : E)
    (hΦ : ContDiffAt ℝ ∞ Φ (s₀, y₀)) :
    HasDerivAt
      (fun s => fderiv ℝ (fun y => Φ (s, y)) y₀ v)
      (fderiv ℝ (fun y => deriv (fun s => Φ (s, y)) s₀) y₀ v)
      s₀ := by
  exact ReasLib.TimeSpace.time_space_commute_at (hΦ.of_le (by simp)) v

theorem fderiv_iteratedDeriv_time_comm {G : ℝ → E → F} (a : ℕ) (t₀ : ℝ) (x : E)
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    fderiv ℝ (fun y => iteratedDeriv a (fun t => G t y) t₀) x
      = iteratedDeriv a (fun t => fderiv ℝ (fun y => G t y) x) t₀ := by
  induction a generalizing G with
  | zero => simp only [iteratedDeriv_zero]
  | succ a ih =>
    have hHcd1 : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry G)) := hG.fderiv_right (by simp)
    have hG' : ContDiff ℝ ∞ (Function.uncurry (fun t y => deriv (fun s => G s y) t)) := by
      have heq : (Function.uncurry (fun t y => deriv (fun s => G s y) t))
          = (fun p : ℝ × E => fderiv ℝ (Function.uncurry G) p (1, 0)) := by
        funext p
        exact ReasLib.TimeSpace.timeDerivative_eq hG p.1 p.2
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)).contDiff.comp hHcd1
    have hlhs : (fun y => iteratedDeriv (a + 1) (fun t => G t y) t₀)
        = (fun y => iteratedDeriv a (fun t => deriv (fun s => G s y) t) t₀) := by
      funext y; rw [iteratedDeriv_succ']
    rw [hlhs, ih hG', iteratedDeriv_succ']
    congr 1
    funext t
    exact fderiv_deriv_time_comm t x hG

theorem fderiv_derivWithin_time_comm {G : ℝ → E → F} {sₜ : Set ℝ} {V : Set E}
    (hsₜ : UniqueDiffOn ℝ sₜ) (hsacc : sₜ ⊆ closure (interior sₜ)) (hV : IsOpen V)
    {t : ℝ} (ht : t ∈ sₜ) {x : E} (hx : x ∈ V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (sₜ ×ˢ V)) :
    fderiv ℝ (fun y => derivWithin (fun s => G s y) sₜ t) x
      = derivWithin (fun s => fderiv ℝ (fun y => G s y) x) sₜ t := by
  set H : ℝ × E → F := Function.uncurry G with hHdef
  set S : Set (ℝ × E) := sₜ ×ˢ V with hSdef
  have hUD : UniqueDiffOn ℝ S := UniqueDiffOn.prod hsₜ hV.uniqueDiffOn
  have hSacc : S ⊆ closure (interior S) := by
    have hsub : interior sₜ ×ˢ V ⊆ interior S := by
      rw [hSdef, interior_prod_eq, hV.interior_eq]
    refine fun q hq => closure_mono hsub ?_
    rw [hSdef] at hq
    rw [closure_prod_eq]
    exact ⟨hsacc hq.1, subset_closure hq.2⟩
  have hmem : (t, x) ∈ S := ⟨ht, hx⟩
  have hHcdOn : ContDiffOn ℝ ∞ H S := hG
  have hHdiffOn : DifferentiableOn ℝ H S := hHcdOn.differentiableOn (by simp)
  have hHcdOn1 : ContDiffOn ℝ ∞ (fderivWithin ℝ H S) S :=
    hHcdOn.fderivWithin hUD (by simp)
  have hHdiffOn1 : DifferentiableOn ℝ (fderivWithin ℝ H S) S := hHcdOn1.differentiableOn (by simp)
  have h2le : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ ∞ := by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top
  have hsymm : IsSymmSndFDerivWithinAt ℝ H S (t, x) :=
    (hHcdOn.contDiffWithinAt hmem).isSymmSndFDerivWithinAt h2le hUD (hSacc hmem) hmem
  have hDs : Set.EqOn (fun y => derivWithin (fun s => G s y) sₜ t)
      (fun y => fderivWithin ℝ H S (t, y) (1, 0)) V := by
    intro y hy
    have hmaps : Set.MapsTo (fun s : ℝ => ((s, y) : ℝ × E)) sₜ S := fun s hs => ⟨hs, hy⟩
    have hpair : HasDerivWithinAt (fun s : ℝ => ((s, y) : ℝ × E)) (1, 0) sₜ t :=
      (hasDerivWithinAt_id t sₜ).prodMk (hasDerivWithinAt_const t sₜ y)
    exact ((hHdiffOn (t, y) ⟨ht, hy⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hpair
      hmaps).derivWithin
      (hsₜ t ht)
  have hFy : Set.EqOn (fun s => fderiv ℝ (fun y => G s y) x)
      (fun s => (fderivWithin ℝ H S (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) sₜ := by
    intro s hs
    have hmaps : Set.MapsTo (fun y : E => ((s, y) : ℝ × E)) V S := fun y hy => ⟨hs, hy⟩
    have hpair : HasFDerivWithinAt (fun y : E => ((s, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) V
      x :=
      ((hasFDerivAt_const (s : ℝ) x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    exact (((hHdiffOn (s, x) ⟨hs, hx⟩).hasFDerivWithinAt.comp x hpair hmaps).hasFDerivAt
      (hV.mem_nhds hx)).fderiv
  rw [(Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hDs).fderiv_eq,
    derivWithin_congr hFy (hFy ht)]
  have hLHS : fderiv ℝ (fun y => fderivWithin ℝ H S (t, y) (1, 0)) x
      = ((fderivWithin ℝ (fderivWithin ℝ H S) S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip
          (1, 0) := by
    have hmaps : Set.MapsTo (fun y : E => ((t, y) : ℝ × E)) V S := fun y hy => ⟨ht, hy⟩
    have hpair : HasFDerivWithinAt (fun y : E => ((t, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) V
      x :=
      ((hasFDerivAt_const (t : ℝ) x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt (fun y : E => fderivWithin ℝ H S (t, y))
        ((fderivWithin ℝ (fderivWithin ℝ H S) S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) V x :=
      (hHdiffOn1 (t, x) ⟨ht, hx⟩).hasFDerivWithinAt.comp x hpair hmaps
    have happly := (ContinuousLinearMap.apply ℝ F
      ((1, 0) : ℝ × E)).hasFDerivAt.comp_hasFDerivWithinAt
      x hcomp
    have happlyFDeriv := (happly.hasFDerivAt (hV.mem_nhds hx)).fderiv
    change fderiv ℝ (fun y => fderivWithin ℝ H S (t, y) (1, 0)) x =
      (ContinuousLinearMap.apply ℝ F (1, 0)).comp
        ((fderivWithin ℝ (fderivWithin ℝ H S) S (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) at happlyFDeriv
    rw [happlyFDeriv]
    ext z
    rfl
  have hRHS : derivWithin (fun s => (fderivWithin ℝ H S (s, x)).comp
    (ContinuousLinearMap.inr ℝ ℝ E))
        sₜ t
      = (fderivWithin ℝ (fderivWithin ℝ H S) S (t, x) (1, 0)).comp
        (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hmaps : Set.MapsTo (fun s : ℝ => ((s, x) : ℝ × E)) sₜ S := fun s hs => ⟨hs, hx⟩
    have hpair : HasDerivWithinAt (fun s : ℝ => ((s, x) : ℝ × E)) (1, 0) sₜ t :=
      (hasDerivWithinAt_id t sₜ).prodMk (hasDerivWithinAt_const t sₜ x)
    have hcomp : HasDerivWithinAt (fun s : ℝ => fderivWithin ℝ H S (s, x))
        (fderivWithin ℝ (fderivWithin ℝ H S) S (t, x) (1, 0)) sₜ t :=
      (hHdiffOn1 (t, x) ⟨ht, hx⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hpair hmaps
    exact (((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.comp_hasDerivWithinAt t hcomp).derivWithin
        (hsₜ t ht)
  rw [hLHS, hRHS]
  ext u
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]
  exact hsymm.eq (0, u) (1, 0)

theorem fderiv_iteratedDerivWithin_time_comm {G : ℝ → E → F} {sₜ : Set ℝ} {V : Set E}
    (hsₜ : UniqueDiffOn ℝ sₜ) (hsacc : sₜ ⊆ closure (interior sₜ)) (hV : IsOpen V)
    (a : ℕ) {t₀ : ℝ} (ht₀ : t₀ ∈ sₜ) {x : E} (hx : x ∈ V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (sₜ ×ˢ V)) :
    fderiv ℝ (fun y => iteratedDerivWithin a (fun t => G t y) sₜ t₀) x
      = iteratedDerivWithin a (fun t => fderiv ℝ (fun y => G t y) x) sₜ t₀ := by
  induction a generalizing G with
  | zero => simp only [iteratedDerivWithin_zero]
  | succ a ih =>
    set S : Set (ℝ × E) := sₜ ×ˢ V with hSdef
    have hUD : UniqueDiffOn ℝ S := UniqueDiffOn.prod hsₜ hV.uniqueDiffOn
    have hG' : ContDiffOn ℝ ∞
        (Function.uncurry (fun t y => derivWithin (fun s => G s y) sₜ t)) S := by
      have hHcdOn1 : ContDiffOn ℝ ∞ (fderivWithin ℝ (Function.uncurry G) S) S :=
        hG.fderivWithin hUD (by simp)
      have heq : Set.EqOn (fun p : ℝ × E => fderivWithin ℝ (Function.uncurry G) S p (1, 0))
          (Function.uncurry (fun t y => derivWithin (fun s => G s y) sₜ t)) S := by
        rintro ⟨t', y'⟩ ⟨ht', hy'⟩
        have hmaps : Set.MapsTo (fun s : ℝ => ((s, y') : ℝ × E)) sₜ S := fun s hs => ⟨hs, hy'⟩
        have hpair : HasDerivWithinAt (fun s : ℝ => ((s, y') : ℝ × E)) (1, 0) sₜ t' :=
          (hasDerivWithinAt_id t' sₜ).prodMk (hasDerivWithinAt_const t' sₜ y')
        exact (((hG.differentiableOn (by simp)) (t', y')
          ⟨ht', hy'⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
          t' hpair hmaps).derivWithin (hsₜ t' ht') |>.symm
      exact (((ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × E)).contDiff.comp_contDiffOn
        hHcdOn1)).congr (fun p hp => (heq hp).symm)
    have hlhs : (fun y => iteratedDerivWithin (a + 1) (fun t => G t y) sₜ t₀)
        = (fun y => iteratedDerivWithin a (fun t => derivWithin (fun s => G s y) sₜ t) sₜ t₀) := by
      funext y; rw [iteratedDerivWithin_succ']
    rw [hlhs, ih hG', iteratedDerivWithin_succ']
    refine iteratedDerivWithin_congr (fun t ht => ?_) ht₀
    exact fderiv_derivWithin_time_comm hsₜ hsacc hV ht hx hG

@[deprecated_arg hsₜ _hsₜ (since := "2026-12-15")]
theorem spatialFDeriv_contDiffOn {G : ℝ → E → F} {sₜ : Set ℝ} {V : Set E}
    (_hsₜ : UniqueDiffOn ℝ sₜ) (hV : IsOpen V)
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (sₜ ×ˢ V)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t y => fderiv ℝ (G t) y)) (sₜ ×ˢ V) := by
  exact fun p hp => (hG p hp).fderiv_prodMk_right hp hV (by simp)

end Analysis
end DifferentialGeometry

end
