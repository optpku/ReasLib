/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.FDeriv.Prod
import ReasLib.Analysis.Calculus.FDeriv.CompactFiber
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Inhomogeneous


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

section VariationalSolution

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

noncomputable local instance parametricLinearODEEndoNormedAddCommGroup :
    NormedAddCommGroup (G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance parametricLinearODEEndoNormedSpace :
    NormedSpace ℝ (G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance parametricLinearODEDerivativeNormedAddCommGroup :
    NormedAddCommGroup (F →L[ℝ] G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance parametricLinearODEDerivativeNormedSpace :
    NormedSpace ℝ (F →L[ℝ] G →L[ℝ] G) :=
  ContinuousLinearMap.toNormedSpace

noncomputable def variationalForcing
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G)
    (x : F) (v : F) (t : ℝ) : G :=
  (fderiv ℝ (fun y => A y t) x) v (linearODESolution A a b' h₀ Z₀ x t)

noncomputable def variationalSolution
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G)
    (x : F) (v : F) : ℝ → G :=
  inhomogLinearODESolution A (fun y t => variationalForcing A a b' h₀ Z₀ y v t)
    a b' h₀ (fun y => (fderiv ℝ Z₀ y) v) x

omit [CompleteSpace G] in
theorem variationalW_initial
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G) (x : F) (v : F) :
    variationalSolution A a b' h₀ Z₀ x v h₀ = (fderiv ℝ Z₀ x) v := by
  unfold variationalSolution
  exact inhomogLinearODESolution_initial _ _ _ _ _ _ _

theorem variationalForcing_continuousOn
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U) (v : F) :
    ContinuousOn (Function.uncurry (fun x t => variationalForcing A a b' h₀ Z₀ x v t))
      (U ×ˢ Set.Ioo a b') := by
  exact (hDA_cont.clm_apply (continuousOn_const (c := v))).clm_apply
    (linearODESolution_continuousOn h₀_mem hU hA_cont hZ₀_cont)

theorem variationalW_hasDerivAt
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    {x : F} (hx : x ∈ U) (v : F) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    HasDerivAt (variationalSolution A a b' h₀ Z₀ x v ·)
      ((fderiv ℝ (fun y => A y t) x) v (linearODESolution A a b' h₀ Z₀ x t)
        + A x t (variationalSolution A a b' h₀ Z₀ x v t)) t := by
  rw [add_comm]
  exact inhomogLinearODESolution_hasDerivAt h₀_mem hA_cont
    (variationalForcing_continuousOn h₀_mem hU hA_cont hDA_cont hZ₀_cont v) hx ht

theorem variationalW_continuousOn
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    (v : F)
    (hZ₀'_cont : ContinuousOn (fun x => (fderiv ℝ Z₀ x) v) U) :
    ContinuousOn
      (Function.uncurry (fun x t => variationalSolution A a b' h₀ Z₀ x v t))
      (U ×ˢ Set.Ioo a b') := by
  have hb_cont : ContinuousOn
      (Function.uncurry (fun x t => variationalForcing A a b' h₀ Z₀ x v t))
      (U ×ˢ Set.Ioo a b') :=
    variationalForcing_continuousOn h₀_mem hU hA_cont hDA_cont hZ₀_cont v
  exact inhomogLinearODESolution_continuousOn (Z₀ := fun y => (fderiv ℝ Z₀ y) v)
    h₀_mem hU hA_cont hb_cont hZ₀'_cont

theorem inhomogLinearODE_unique_on_Ioo
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : ℝ → (G →L[ℝ] G)} {b : ℝ → G} {a b' h₀ : ℝ}
    (ht₀ : h₀ ∈ Set.Ioo a b')
    (hA_cont : ContinuousOn A (Set.Ioo a b'))
    {Z₁ Z₂ : ℝ → G}
    (hZ₁ : ∀ t ∈ Set.Ioo a b', HasDerivAt Z₁ (A t (Z₁ t) + b t) t)
    (hZ₂ : ∀ t ∈ Set.Ioo a b', HasDerivAt Z₂ (A t (Z₂ t) + b t) t)
    (heq : Z₁ h₀ = Z₂ h₀) :
    Set.EqOn Z₁ Z₂ (Set.Ioo a b') := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b') :
      HasDerivAt (fun s => Z₁ s - Z₂ s) (A t (Z₁ t - Z₂ t)) t := by
    simpa only [map_sub, add_sub_add_right_eq_sub] using (hZ₁ t ht).fun_sub (hZ₂ t ht)
  have hzero (t : ℝ) (_ : t ∈ Ioo a b') :
      HasDerivAt (fun _ : ℝ => (0 : G)) (A t 0) t := by
    rw [map_zero]
    exact hasDerivAt_const _ _
  intro t ht
  exact sub_eq_zero.mp (linearODE_unique_on_Ioo ht₀ hA_cont hd hzero
    (sub_eq_zero.mpr heq) ht)

/-- Identify a variation by its initial value and linearized equation. -/
private theorem variationalW_eq_of_hasDerivAt
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Ioo a b') {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (uncurry A) (U ×ˢ Ioo a b'))
    (hDA_cont : ContinuousOn (uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Ioo a b')) (hZ₀_cont : ContinuousOn Z₀ U) {x : F} (hx : x ∈ U)
    (v : F) {t : ℝ} (ht : t ∈ Ioo a b') (W : ℝ → G)
    (hi : W h₀ = fderiv ℝ Z₀ x v)
    (hd : ∀ s ∈ Ioo a b', HasDerivAt W
      (fderiv ℝ (fun y => A y s) x v (linearODESolution A a b' h₀ Z₀ x s) + A x s (W s)) s) :
    variationalSolution A a b' h₀ Z₀ x v t = W t := by
  refine inhomogLinearODE_unique_on_Ioo h₀_mem
    (ContinuousOn.uncurry_left x hx hA_cont) (b := variationalForcing A a b' h₀ Z₀ x v)
    ?_ ?_ ((variationalW_initial A a b' h₀ Z₀ x v).trans hi.symm) ht
  · intro s hs
    rw [add_comm]
    exact variationalW_hasDerivAt h₀_mem hU hA_cont hDA_cont hZ₀_cont hx v hs
  · intro s hs
    rw [add_comm]
    exact hd s hs

/-- The variation as a single operator-valued solution. Its forcing is
the derivative of the coefficient evaluated on the original trajectory. -/
noncomputable def variationalOperator
    (A : F → ℝ → (G →L[ℝ] G)) (a b' h₀ : ℝ) (Z₀ : F → G) :
    F → ℝ → (F →L[ℝ] G) :=
  inhomogLinearODESolution
    (fun x s => ContinuousLinearMap.compL ℝ F G G (A x s))
    (fun x s => (ContinuousLinearMap.apply ℝ G
      (linearODESolution A a b' h₀ Z₀ x s)).comp (fderiv ℝ (fun y => A y s) x))
    a b' h₀ (fderiv ℝ Z₀)

/-- Evaluation intertwines the operator equation and each directional equation. -/
theorem variationalOperator_apply
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Ioo a b') {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (uncurry A) (U ×ˢ Ioo a b'))
    (hDA_cont : ContinuousOn (uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Ioo a b')) (hZ₀_cont : ContinuousOn Z₀ U) {x : F} (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ Ioo a b') (v : F) :
    variationalOperator A a b' h₀ Z₀ x t v = variationalSolution A a b' h₀ Z₀ x v t := by
  let C := fun x s => ContinuousLinearMap.compL ℝ F G G (A x s)
  let B := fun x s => (ContinuousLinearMap.apply ℝ G
    (linearODESolution A a b' h₀ Z₀ x s)).comp (fderiv ℝ (fun y => A y s) x)
  have hC : ContinuousOn (uncurry C) (U ×ˢ Ioo a b') :=
    (ContinuousLinearMap.compL ℝ F G G).continuous.comp_continuousOn hA_cont
  have hB : ContinuousOn (uncurry B) (U ×ˢ Ioo a b') :=
    ((ContinuousLinearMap.apply ℝ G).continuous.comp_continuousOn
      (linearODESolution_continuousOn h₀_mem hU hA_cont hZ₀_cont)).clm_comp hDA_cont
  refine (variationalW_eq_of_hasDerivAt h₀_mem hU hA_cont hDA_cont hZ₀_cont hx v ht
    (fun s => variationalOperator A a b' h₀ Z₀ x s v) ?_ ?_).symm
  · exact congrArg (fun L : F →L[ℝ] G => L v)
      (inhomogLinearODESolution_initial C B a b' h₀ (fderiv ℝ Z₀) x)
  · intro s hs
    rw [add_comm]
    exact (inhomogLinearODESolution_hasDerivAt (Z₀ := fderiv ℝ Z₀) h₀_mem hC hB hx hs).map_clm
      (ContinuousLinearMap.apply ℝ G v)

theorem variationalW_add_in_v
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    {x : F} (hx : x ∈ U) (v₁ v₂ : F) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    variationalSolution A a b' h₀ Z₀ x (v₁ + v₂) t =
      variationalSolution A a b' h₀ Z₀ x v₁ t + variationalSolution A a b' h₀ Z₀ x v₂ t := by
  simp only [← variationalOperator_apply h₀_mem hU hA_cont hDA_cont hZ₀_cont hx ht, map_add]

theorem variationalW_smul_in_v
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    {x : F} (hx : x ∈ U) (c : ℝ) (v : F) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    variationalSolution A a b' h₀ Z₀ x (c • v) t = c • variationalSolution A a b' h₀ Z₀ x v t := by
  simp only [← variationalOperator_apply h₀_mem hU hA_cont hDA_cont hZ₀_cont hx ht, map_smul]

theorem variationalW_linear_in_v
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    (∀ v₁ v₂ : F, variationalSolution A a b' h₀ Z₀ x (v₁ + v₂) t =
        variationalSolution A a b' h₀ Z₀ x v₁ t + variationalSolution A a b' h₀ Z₀ x v₂ t) ∧
    (∀ (c : ℝ) (v : F), variationalSolution A a b' h₀ Z₀ x (c • v) t =
        c • variationalSolution A a b' h₀ Z₀ x v t) :=
  ⟨fun v₁ v₂ => variationalW_add_in_v h₀_mem hU hA_cont hDA_cont hZ₀_cont hx v₁ v₂ ht,
   fun c v => variationalW_smul_in_v h₀_mem hU hA_cont hDA_cont hZ₀_cont hx c v ht⟩

/-- Realize the directional solution as a continuous linear map, retaining
definitional evaluation at a direction. The bound comes from the operator ODE. -/
noncomputable def variationalWClm
    {A : F → ℝ → (G →L[ℝ] G)} {a b' : ℝ}
    {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {Z₀ : F → G}
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    F →L[ℝ] G :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun v => variationalSolution A a b' h₀ Z₀ x v t
      map_add' := fun v₁ v₂ =>
        variationalW_add_in_v h₀_mem hU hA_cont hDA_cont hZ₀_cont hx v₁ v₂ ht
      map_smul' := fun c v => by
        have h := variationalW_smul_in_v h₀_mem hU hA_cont hDA_cont hZ₀_cont
          hx c v ht
        simpa using h }
    (by
      refine ⟨‖variationalOperator A a b' h₀ Z₀ x t‖, fun v => ?_⟩
      change ‖variationalSolution A a b' h₀ Z₀ x v t‖ ≤ _
      rw [← variationalOperator_apply h₀_mem hU hA_cont hDA_cont hZ₀_cont hx ht]
      exact ContinuousLinearMap.le_opNorm _ _)

theorem variationalW_clm_apply
    {A : F → ℝ → (G →L[ℝ] G)} {a b' : ℝ}
    {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {Z₀ : F → G}
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') (v : F) :
    variationalWClm h₀_mem hU hA_cont hDA_cont hZ₀_cont hx ht v
      = variationalSolution A a b' h₀ Z₀ x v t := rfl

omit [NormedSpace ℝ F] in
@[deprecated_arg hK_nn _hK_nn (since := "2026-12-15")]
theorem linearODESolution_dist_le
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    {x₁ x₂ : F} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U)
    {α β : ℝ} (hα_lt : a < α) (hβ_lt : β < b')
    (hh₀_mem : h₀ ∈ Set.Icc α β)
    {K η : ℝ} (_hK_nn : 0 ≤ K)
    (hA₁_bd : ∀ s ∈ Set.Icc α β, ‖A x₁ s‖ ≤ K)
    (hdiff_bd : ∀ s ∈ Set.Icc α β,
      ‖(A x₂ s - A x₁ s) (linearODESolution A a b' h₀ Z₀ x₂ s)‖ ≤ η)
    {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ‖linearODESolution A a b' h₀ Z₀ x₁ t - linearODESolution A a b' h₀ Z₀ x₂ t‖
      ≤ gronwallBound ‖Z₀ x₁ - Z₀ x₂‖ K η |t - h₀| := by
  have hsub : Icc α β ⊆ Ioo a b' := Icc_subset_Ioo hα_lt hβ_lt
  exact linearODE_gronwall (A₁ := A x₁) (A₂ := A x₂) hh₀_mem ht
    (fun s hs => linearODESolution_hasDerivAt h₀_mem hA_cont hx₁ (hsub hs))
    (fun s hs => linearODESolution_hasDerivAt h₀_mem hA_cont hx₂ (hsub hs))
    (by rw [linearODESolution_initial, linearODESolution_initial]) hA₁_bd hdiff_bd

omit [CompleteSpace G] in
@[deprecated_arg hr₀_nn _hr₀_nn (since := "2026-12-15"),
  deprecated_arg hR_cont _hR_cont (since := "2026-12-15")]
theorem norm_le_gronwallBound_on_Icc
    {R R' : ℝ → G} {α β h₀ t r₀ K η : ℝ}
    (hh₀_mem : h₀ ∈ Set.Icc α β) (ht_mem : t ∈ Set.Icc α β)
    (_hr₀_nn : 0 ≤ r₀) (hK_nn : 0 ≤ K) (hη_nn : 0 ≤ η)
    (_hR_cont : ContinuousOn R (Set.Icc α β))
    (hR_deriv : ∀ s ∈ Set.Icc α β, HasDerivAt R (R' s) s)
    (hR_initial : ‖R h₀‖ ≤ r₀)
    (hR_bd : ∀ s ∈ Set.Icc α β, ‖R' s‖ ≤ K * ‖R s‖ + η) :
    ‖R t‖ ≤ gronwallBound r₀ K η (β - α) := by
  exact norm_le_gronwallBound_of_hasDerivAt_Icc hh₀_mem ht_mem hK_nn hη_nn
    hR_deriv hR_initial hR_bd

@[deprecated_arg ha_lt_α _ha_lt_α (since := "2026-12-15"),
  deprecated_arg hβ_lt_b' _hβ_lt_b' (since := "2026-12-15")]
theorem linearODESolution_local_lipschitz_on_Icc
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F}
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hA_diff : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      HasFDerivAt (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y)
    {x : F} {α β δ M P Q L : ℝ}
    (hx : x ∈ U)
    (_ha_lt_α : a < α) (_hβ_lt_b' : β < b')
    (hh₀_mem : h₀ ∈ Set.Icc α β)
    (hIcc_sub : Set.Icc α β ⊆ Set.Ioo a b')
    (hclosedBall_sub : Metric.closedBall x δ ⊆ U)
    (hδ_nn : 0 ≤ δ) (hM_nn : 0 ≤ M) (hP_nn : 0 ≤ P)
    (hQ_nn : 0 ≤ Q) (hL_nn : 0 ≤ L)
    (hAx_bd : ∀ s ∈ Set.Icc α β, ‖A x s‖ ≤ M)
    (hDA_bd : ∀ y ∈ Metric.closedBall x δ, ∀ s ∈ Set.Icc α β,
      ‖fderiv ℝ (fun z => A z s) y‖ ≤ P)
    (hZ_bd : ∀ y ∈ Metric.closedBall x δ, ∀ s ∈ Set.Icc α β,
      ‖linearODESolution A a b' h₀ Z₀ y s‖ ≤ Q)
    (hDZ₀_bd : ∀ y ∈ Metric.closedBall x δ, ‖fderiv ℝ Z₀ y‖ ≤ L)
    (hZ₀_diff : ∀ y ∈ U, HasFDerivAt Z₀ (fderiv ℝ Z₀ y) y) :
    ∀ h : F, ‖h‖ ≤ δ → ∀ s ∈ Set.Icc α β,
      ‖linearODESolution A a b' h₀ Z₀ (x + h) s -
          linearODESolution A a b' h₀ Z₀ x s‖ ≤
        gronwallBound L M (P * Q) (β - α) * ‖h‖ := by
  intro h hh s hs
  have hm : x + h ∈ closedBall x δ := by simpa [mem_closedBall, dist_eq_norm] using hh
  have hv : Convex ℝ (closedBall x δ) := convex_closedBall x δ
  have hi : ‖Z₀ (x + h) - Z₀ x‖ ≤ L * ‖h‖ := by
    simpa using hv.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hZ₀_diff y (hclosedBall_sub hy)).differentiableAt)
      hDZ₀_bd (mem_closedBall_self hδ_nn) hm
  rw [← gronwallBound_mul_right, norm_sub_rev]
  refine le_trans (linearODE_gronwall (A₁ := A x) (A₂ := A (x + h)) hh₀_mem hs
    (fun t ht => linearODESolution_hasDerivAt h₀_mem hA_cont hx (hIcc_sub ht))
    (fun t ht => linearODESolution_hasDerivAt h₀_mem hA_cont (hclosedBall_sub hm) (hIcc_sub ht))
    (r := L * ‖h‖) (η := P * Q * ‖h‖) ?_ hAx_bd ?_)
    (gronwallBound_mono (mul_nonneg hL_nn (norm_nonneg _))
      (mul_nonneg (mul_nonneg hP_nn hQ_nn) (norm_nonneg _)) hM_nn
      (abs_sub_le_iff.mpr ⟨sub_le_sub hs.2 hh₀_mem.1, sub_le_sub hh₀_mem.2 hs.1⟩))
  · rw [linearODESolution_initial, linearODESolution_initial, norm_sub_rev]
    exact hi
  · intro t ht
    have hdiff : ‖A (x + h) t - A x t‖ ≤ P * ‖h‖ := by
      simpa using hv.norm_image_sub_le_of_norm_fderiv_le (f := fun y => A y t)
        (fun y hy => (hA_diff y (hclosedBall_sub hy) t (hIcc_sub ht)).differentiableAt)
        (fun y hy => hDA_bd y hy t ht) (mem_closedBall_self hδ_nn) hm
    rw [mul_right_comm P Q]
    exact ((A (x + h) t - A x t).le_of_opNorm_le hdiff _).trans
      (mul_le_mul_of_nonneg_left (hZ_bd _ hm _ ht) (mul_nonneg hP_nn (norm_nonneg _)))

@[deprecated_arg hDZ₀_cont _hDZ₀_cont (since := "2026-12-15")]
theorem linearODESolution_hasFDerivAt_param
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hA_diff : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      HasFDerivAt (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y)
    (hZ₀_cont : ContinuousOn Z₀ U)
    (_hDZ₀_cont : ContinuousOn (fun x => fderiv ℝ Z₀ x) U)
    (hZ₀_diff : ∀ y ∈ U, HasFDerivAt Z₀ (fderiv ℝ Z₀ y) y)
    {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Set.Ioo a b') :
    HasFDerivAt (fun y => linearODESolution A a b' h₀ Z₀ y t)
      (variationalWClm h₀_mem hU hA_cont hDA_cont hZ₀_cont hx ht) x := by
  let Z := linearODESolution A a b' h₀ Z₀
  let W := variationalSolution A a b' h₀ Z₀ x
  let R (h : F) (s : ℝ) := Z (x + h) s - Z x s - W h s
  have hc : h₀ ∈ uIcc h₀ t := left_mem_uIcc
  have ht' : t ∈ uIcc h₀ t := right_mem_uIcc
  have hsub := (ordConnected_Ioo (a := a) (b := b')).uIcc_subset h₀_mem ht
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((ContinuousOn.uncurry_left x hx hA_cont).mono hsub)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  change (fun h => R h t) =o[𝓝 0] fun h => h
  refine isLittleO_of_gronwall (R := R) hc ht' ?_ M ?_
  · simpa only [R, Z, W, linearODESolution_initial, variationalW_initial] using
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hZ₀_diff x hx))
  intro ε hε
  -- Differentiate the coefficient at a variable point z, keeping the
  -- perturbed solution Z y frozen. Its continuity handles the mixed term.
  let B (s : ℝ) (y z : F) := A z s (Z y s)
  let D (s : ℝ) (y z : F) := (ContinuousLinearMap.apply ℝ G (Z y s)).comp
    (fderiv ℝ (fun w => A w s) z)
  have hB (s : ℝ) (hs : s ∈ uIcc h₀ t) (y z : F) (hz : z ∈ U) :
      HasFDerivAt (B s y) (D s y z) z :=
    (ContinuousLinearMap.apply ℝ G (Z y s)).hasFDerivAt.comp z (hA_diff z hz s (hsub hs))
  have hZ := linearODESolution_continuousOn h₀_mem hU hA_cont hZ₀_cont
  have hD (s : ℝ) (hs : s ∈ uIcc h₀ t) :
      ContinuousAt (fun p : ℝ × F × F => D p.1 p.2.1 p.2.2) (s, x, x) := by
    have hm : U ×ˢ Ioo a b' ∈ 𝓝 (x, s) := (hU.prod isOpen_Ioo).mem_nhds ⟨hx, hsub hs⟩
    have hz := (hZ.continuousAt hm).comp (x := (s, x, x))
      (f := fun p : ℝ × F × F => (p.2.1, p.1)) (by fun_prop)
    have ha := (hDA_cont.continuousAt hm).comp (x := (s, x, x))
      (f := fun p : ℝ × F × F => (p.2.2, p.1)) (by fun_prop)
    exact ((ContinuousLinearMap.apply ℝ G).continuous.continuousAt.comp hz).clm_comp ha
  obtain ⟨d, hd, herr⟩ := isCompact_uIcc.exists_pos_forall_norm_sub_sub_le
    (hU.mem_nhds hx) hB hD hε
  have hu : ∀ᶠ h in 𝓝 (0 : F), x + h ∈ U :=
    (continuousAt_const.add continuousAt_id).eventually (hU.mem_nhds (by simpa using hx))
  filter_upwards [hu, Metric.ball_mem_nhds (0 : F) hd] with h hy hh
  have hh' : ‖h‖ < d := by simpa using hh
  intro s hs
  have hdZ (y : F) (hy : y ∈ U) : HasDerivAt (Z y) (A y s (Z y s)) s :=
    linearODESolution_hasDerivAt h₀_mem hA_cont hy (hsub hs)
  have hdW := variationalW_hasDerivAt h₀_mem hU hA_cont hDA_cont hZ₀_cont hx h (hsub hs)
  let e := B s (x + h) (x + h) - B s (x + h) x - D s x x h
  refine ⟨A x s (R h s) + e, ?_, (norm_add_le _ _).trans
    (add_le_add ((A x s).le_of_opNorm_le (hM s hs) _) (herr s hs h hh' h hh'))⟩
  have hder := ((hdZ (x + h) hy).sub (hdZ x hx)).sub hdW
  apply hder.hasDerivWithinAt.congr_deriv
  simp only [R, e, B, D, W, Z, map_sub, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  abel

omit [NormedSpace ℝ F] in
private theorem linearODESolution_partial_t_continuousOn
    {A : F → ℝ → (G →L[ℝ] G)} {a b' h₀ : ℝ} {Z₀ : F → G}
    (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ₀_cont : ContinuousOn Z₀ U) :
    ContinuousOn
      (fun p : F × ℝ => A p.1 p.2 (linearODESolution A a b' h₀ Z₀ p.1 p.2))
      (U ×ˢ Set.Ioo a b') := by
  exact hA_cont.clm_apply (linearODESolution_continuousOn h₀_mem hU hA_cont hZ₀_cont)

private theorem linearODESolution_hasFDerivAt_joint
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA_cont : ContinuousOn (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hDA_cont : ContinuousOn
      (Function.uncurry fun x t => fderiv ℝ (fun y => A y t) x)
      (U ×ˢ Set.Ioo a b'))
    (hA_diff : ∀ y ∈ U, ∀ s ∈ Set.Ioo a b',
      HasFDerivAt (fun z => A z s) (fderiv ℝ (fun z => A z s) y) y)
    (hZ₀_cont : ContinuousOn Z₀ U)
    (hDZ₀_cont : ContinuousOn (fun x => fderiv ℝ Z₀ x) U)
    (hZ₀_diff : ∀ y ∈ U, HasFDerivAt Z₀ (fderiv ℝ Z₀ y) y)
    {x₀ : F} (hx₀ : x₀ ∈ U) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b') :
    HasFDerivAt (Function.uncurry (linearODESolution A a b' h₀ Z₀))
      ((variationalWClm h₀_mem hU hA_cont hDA_cont hZ₀_cont hx₀ ht₀).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (A x₀ t₀ (linearODESolution A a b' h₀ Z₀ x₀ t₀))))
      (x₀, t₀) := by
  have hu : U ×ˢ Ioo a b' ∈ 𝓝 (x₀, t₀) := (hU.prod isOpen_Ioo).mem_nhds ⟨hx₀, ht₀⟩
  refine HasFDerivAt.coprod_of_hasDerivAt_snd
    (v := fun p => A p.1 p.2 (linearODESolution A a b' h₀ Z₀ p.1 p.2))
    (linearODESolution_hasFDerivAt_param h₀_mem hU hA_cont hDA_cont
      hA_diff hZ₀_cont hDZ₀_cont hZ₀_diff hx₀ ht₀) ?_
    ((linearODESolution_partial_t_continuousOn h₀_mem hU hA_cont hZ₀_cont).continuousAt hu)
  filter_upwards [hu] with p hp
  exact linearODESolution_hasDerivAt h₀_mem hA_cont hp.1 hp.2

end VariationalSolution

section Regularity

universe u v

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set F} {a b h₀ : ℝ}

/-- Regularity at order n, with the target left free for the induction. -/
private def RegularLinearSolutionOn (U : Set F) (a b h₀ : ℝ) (n : ℕ) (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] : Prop :=
  ∀ {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G},
    ContDiffOn ℝ (n : ℕ∞) (uncurry A) (U ×ˢ Ioo a b) →
    ContDiffOn ℝ (n : ℕ∞) Z₀ U →
    ContDiffOn ℝ (n : ℕ∞) (uncurry (linearODESolution A a b h₀ Z₀)) (U ×ˢ Ioo a b)

private theorem regularLinearSolution_zero (ht : h₀ ∈ Ioo a b) (hU : IsOpen U)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] :
    RegularLinearSolutionOn U a b h₀ 0 G := by
  intro A Z₀ hA hZ₀
  exact contDiffOn_zero.mpr
    (linearODESolution_continuousOn ht hU hA.continuousOn hZ₀.continuousOn)

/-- One derivative is the pair consisting of the operator variation and the
velocity. The same induction hypothesis applies to the augmented operator equation. -/
private theorem regularLinearSolution_succ (ht : h₀ ∈ Ioo a b) (hU : IsOpen U)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {n : ℕ}
    (ih : RegularLinearSolutionOn U a b h₀ n G)
    (ihOp : RegularLinearSolutionOn U a b h₀ n ((F →L[ℝ] G) × ℝ)) :
    RegularLinearSolutionOn U a b h₀ (n + 1) G := by
  intro A Z₀ hA hZ₀
  let S := U ×ˢ Ioo a b
  let Z := linearODESolution A a b h₀ Z₀
  have hS : IsOpen S := hU.prod isOpen_Ioo
  have hAn : ContDiffOn ℝ (n : ℕ∞) (uncurry A) S := hA.of_le (by norm_cast; omega)
  have hZ : ContDiffOn ℝ (n : ℕ∞) (uncurry Z) S :=
    ih hAn (hZ₀.of_le (by norm_cast; omega))
  have hDA : ContDiffOn ℝ (n : ℕ∞) (uncurry fun x t => fderiv ℝ (fun y => A y t) x) S :=
    hA.fderiv_prodMk_left hS (by norm_cast)
  have hDZ : ContDiffOn ℝ (n : ℕ∞) (fderiv ℝ Z₀) U := hZ₀.fderiv_of_isOpen hU (by norm_cast)
  have hdA (x) (hx : x ∈ U) (t) (ht' : t ∈ Ioo a b) :
      HasFDerivAt (fun y => A y t) (fderiv ℝ (fun y => A y t) x) x := by
    have h : DifferentiableAt ℝ (uncurry A) (x,t) := (hA.differentiableOn (by simp) (x, t) ⟨hx, ht'⟩).differentiableAt
      (hS.mem_nhds ⟨hx, ht'⟩)
    exact (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).differentiableAt.hasFDerivAt
  have hdZ (x) (hx : x ∈ U) : HasFDerivAt Z₀ (fderiv ℝ Z₀ x) x :=
    ((hZ₀.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  let C := fun x s => ContinuousLinearMap.compL ℝ F G G (A x s)
  let B := fun x s => (ContinuousLinearMap.apply ℝ G
    (Z x s)).comp (fderiv ℝ (fun y => A y s) x)
  have hC : ContDiffOn ℝ (n : ℕ∞) (uncurry C) S :=
    (ContinuousLinearMap.compL ℝ F G G).contDiff.comp_contDiffOn hAn
  have hB : ContDiffOn ℝ (n : ℕ∞) (uncurry B) S :=
    ((ContinuousLinearMap.apply ℝ G).contDiff.comp_contDiffOn hZ).clm_comp hDA
  have hCoeff : ContDiffOn ℝ (n : ℕ∞) (uncurry (inhomogAugmentedCoeff C B)) S :=
    (_root_.ODE.affineLift ℝ (F →L[ℝ] G)).contDiff.comp_contDiffOn (hC.prodMk hB)
  have hW : ContDiffOn ℝ (n : ℕ∞) (uncurry (variationalOperator A a b h₀ Z₀)) S :=
    contDiff_fst.comp_contDiffOn (ihOp hCoeff
      (hDZ.prodMk (contDiffOn_const (c := (1 : ℝ)))))
  let velocity := fun p : F × ℝ => ContinuousLinearMap.toSpanSingleton ℝ (A p.1 p.2 (Z p.1 p.2))
  have hv : ContDiffOn ℝ (n : ℕ∞) velocity S :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := G)).contDiff.comp_contDiffOn
      (hAn.clm_apply hZ)
  have hd (p : F × ℝ) (hp : p ∈ S) :
      HasFDerivAt (uncurry Z)
        ((variationalOperator A a b h₀ Z₀ p.1 p.2).coprod (velocity p)) p := by
    have heq : variationalOperator A a b h₀ Z₀ p.1 p.2 =
        variationalWClm ht hU hAn.continuousOn hDA.continuousOn hZ₀.continuousOn hp.1 hp.2 :=
      ContinuousLinearMap.ext (variationalOperator_apply ht hU hAn.continuousOn
        hDA.continuousOn hZ₀.continuousOn hp.1 hp.2)
    rw [heq]
    exact linearODESolution_hasFDerivAt_joint ht hU hAn.continuousOn hDA.continuousOn
      hdA hZ₀.continuousOn hDZ.continuousOn hdZ hp.1 hp.2
  rw [Nat.cast_succ, WithTop.coe_add, WithTop.coe_one]
  exact contDiffOn_succ_of_hasFDerivAt_coprod hS hW hv hd

-- Taking continuous linear maps from F preserves this universe. This auxiliary
-- induction supplies the operator case even when F lives in a larger universe than G.
private theorem regularLinearSolution_max (ht : h₀ ∈ Ioo a b) (hU : IsOpen U) (n : ℕ)
    (G : Type (max u v)) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] :
    RegularLinearSolutionOn U a b h₀ n G := by
  induction n generalizing G with
  | zero => exact regularLinearSolution_zero ht hU G
  | succ n ih => exact regularLinearSolution_succ ht hU (ih G) (ih _)

end Regularity

universe u v

/-- Joint smooth dependence for linear ODEs, with arbitrary normed parameter
space and Banach target. -/
theorem linearODESolution_contDiffOn
    {F : Type u} {G : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (n : ℕ)
    (hA : ContDiffOn ℝ (n : ℕ∞) (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ₀ : ContDiffOn ℝ (n : ℕ∞) Z₀ U) :
    ContDiffOn ℝ (n : ℕ∞)
      (Function.uncurry (linearODESolution A a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b') := by
  have hr : RegularLinearSolutionOn U a b' h₀ n G := by
    clear hA hZ₀
    induction n with
    | zero => exact regularLinearSolution_zero h₀_mem hU G
    | succ n ih =>
      exact regularLinearSolution_succ h₀_mem hU ih
        (regularLinearSolution_max.{u, v} h₀_mem hU n _)
  exact hr hA hZ₀

section CInfinityRegularity

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem linearODESolution_contDiffOn_top
    {A : F → ℝ → (G →L[ℝ] G)} {Z₀ : F → G}
    {a b' : ℝ} {h₀ : ℝ} (h₀_mem : h₀ ∈ Set.Ioo a b')
    {U : Set F} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry A) (U ×ˢ Set.Ioo a b'))
    (hZ₀ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Z₀ U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (linearODESolution A a b' h₀ Z₀))
      (U ×ˢ Set.Ioo a b') := by
  rw [contDiffOn_infty]
  intro k
  exact linearODESolution_contDiffOn h₀_mem hU k
    (hA.of_le (by exact_mod_cast le_top)) (hZ₀.of_le (by exact_mod_cast le_top))

end CInfinityRegularity

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
