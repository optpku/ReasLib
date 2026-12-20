/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.Deriv.LinearMap
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Continuity


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

section Inhomogeneous

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

noncomputable def inhomogAugmentedCoeff
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G) (x : F) (t : ℝ) :
    (G × ℝ) →L[ℝ] (G × ℝ) :=
  _root_.ODE.affineLift ℝ G (A x t, b x t)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace G] in
@[simp] lemma inhomogAugmentedCoeff_apply
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G) (x : F) (t : ℝ) (gc : G × ℝ) :
    inhomogAugmentedCoeff A b x t gc = (A x t gc.1 + gc.2 • b x t, 0) := by
  simp [inhomogAugmentedCoeff]

omit [NormedSpace ℝ F] [CompleteSpace G] in
private lemma inhomogAugmentedCoeff_continuousOn
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {U : Set F} {a b' : ℝ}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hb_cont : ContinuousOn (Function.uncurry b) (U ×ˢ Set.Ioo a b')) :
    ContinuousOn (Function.uncurry (inhomogAugmentedCoeff A b))
      (U ×ˢ Set.Ioo a b') := by
  exact (_root_.ODE.affineLift ℝ G).continuous.comp_continuousOn
    (hA_cont.prodMk hb_cont)

def HasInhomogLinearODESolution
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G)
    (a b' h₀ : ℝ) (Z₀ : F → G) (x : F) : Prop :=
  ∃ Z : ℝ → G, Z h₀ = Z₀ x ∧
    ∀ t ∈ Set.Ioo a b', HasDerivAt Z (A x t (Z t) + b x t) t

noncomputable def inhomogLinearODESolution
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G)
    (a b' h₀ : ℝ) (Z₀ : F → G) : F → ℝ → G :=
  fun x t =>
    (linearODESolution (inhomogAugmentedCoeff A b) a b' h₀
      (fun y => (Z₀ y, (1 : ℝ))) x t).1

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace G] in
theorem inhomogLinearODESolution_initial
    (A : F → ℝ → (G →L[ℝ] G)) (b : F → ℝ → G)
    (a b' h₀ : ℝ) (Z₀ : F → G) (x : F) :
    inhomogLinearODESolution A b a b' h₀ Z₀ x h₀ = Z₀ x := by
  unfold inhomogLinearODESolution
  rw [linearODESolution_initial]

omit [NormedSpace ℝ F] in
private theorem inhomogLinearODESolution_second_eq_one
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hb_cont : ContinuousOn (Function.uncurry b) (U ×ˢ Set.Ioo a b'))
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    (linearODESolution (inhomogAugmentedCoeff A b) a b' h₀
        (fun y => (Z₀ y, (1 : ℝ))) x t).2 = 1 := by
  set AHat : F → ℝ → (G × ℝ) →L[ℝ] (G × ℝ) := inhomogAugmentedCoeff A b with hAHat_def
  set ZHat : ℝ → G × ℝ := fun s =>
    linearODESolution AHat a b' h₀ (fun y => (Z₀ y, (1 : ℝ))) x s with hZHat_def
  have hAHat_cont : ContinuousOn (Function.uncurry AHat) (U ×ˢ Set.Ioo a b') :=
    inhomogAugmentedCoeff_continuousOn hA_cont hb_cont
  have hZHat_deriv : ∀ s ∈ Set.Ioo a b',
      HasDerivAt ZHat (AHat x s (ZHat s)) s :=
    fun s hs => linearODESolution_hasDerivAt h₀_mem hAHat_cont hx hs
  have hZHat_initial : ZHat h₀ = (Z₀ x, (1 : ℝ)) := linearODESolution_initial _ _ _ _ _ _
  set w : ℝ → ℝ := fun s => (ZHat s).2 with hw_def
  have hw_initial : w h₀ = 1 := by
    change (ZHat h₀).2 = 1
    rw [hZHat_initial]
  have hd (s : ℝ) (hs : s ∈ Ioo a b') : HasDerivAt w 0 s :=
    (hZHat_deriv s hs).map_clm (ContinuousLinearMap.snd ℝ G ℝ)
  exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h₀_mem).trans hw_initial

omit [NormedSpace ℝ F] in
theorem inhomogLinearODESolution_hasDerivAt
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hb_cont : ContinuousOn (Function.uncurry b) (U ×ˢ Set.Ioo a b'))
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    HasDerivAt (inhomogLinearODESolution A b a b' h₀ Z₀ x ·)
      (A x t (inhomogLinearODESolution A b a b' h₀ Z₀ x t) + b x t) t := by
  set AHat : F → ℝ → (G × ℝ) →L[ℝ] (G × ℝ) := inhomogAugmentedCoeff A b with hAHat_def
  set ZHat : ℝ → G × ℝ := fun s =>
    linearODESolution AHat a b' h₀ (fun y => (Z₀ y, (1 : ℝ))) x s with hZHat_def
  have hAHat_cont : ContinuousOn (Function.uncurry AHat) (U ×ˢ Set.Ioo a b') :=
    inhomogAugmentedCoeff_continuousOn hA_cont hb_cont
  have hZHat_deriv : HasDerivAt ZHat (AHat x t (ZHat t)) t :=
    linearODESolution_hasDerivAt h₀_mem hAHat_cont hx ht
  have h_snd_one : (ZHat t).2 = 1 :=
    inhomogLinearODESolution_second_eq_one
      h₀_mem hA_cont hb_cont hx ht
  have h := hZHat_deriv.map_clm (ContinuousLinearMap.fst ℝ G ℝ)
  change HasDerivAt (fun u => (ZHat u).1)
    (A x t (ZHat t).1 + (ZHat t).2 • b x t) t at h
  rw [h_snd_one, one_smul] at h
  exact h

omit [NormedSpace ℝ F] in
theorem inhomogLinearODESolution_continuousOn
    {A : F → ℝ → (G →L[ℝ] G)} {b : F → ℝ → G}
    {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hb_cont : ContinuousOn (Function.uncurry b) (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U) :
    ContinuousOn
      (Function.uncurry (inhomogLinearODESolution A b a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b') := by
  set AHat : F → ℝ → (G × ℝ) →L[ℝ] (G × ℝ) := inhomogAugmentedCoeff A b with hAHat_def
  have hAHat_cont : ContinuousOn (Function.uncurry AHat) (U ×ˢ Set.Ioo a b') :=
    inhomogAugmentedCoeff_continuousOn hA_cont hb_cont
  have hZHat₀_cont : ContinuousOn (fun y => (Z₀ y, (1 : ℝ))) U :=
    hZ₀_cont.prodMk continuousOn_const
  have h_aug_cont : ContinuousOn
      (Function.uncurry
        (linearODESolution AHat a b' h₀ (fun y => (Z₀ y, (1 : ℝ)))))
      (U ×ˢ Set.Ioo a b') :=
    linearODESolution_continuousOn h₀_mem hU hAHat_cont hZHat₀_cont
  exact continuous_fst.comp_continuousOn h_aug_cont

end Inhomogeneous

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
