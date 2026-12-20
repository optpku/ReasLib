/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Multilinear
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.Derivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Differentiating covariant tensors on a fixed fiber

Derivatives of the components determine all fixed-slot derivatives.
For an affine change of the arguments, the difference from fixed-slot
evaluation has a derivative even when the tensor is only continuous
in each evaluation. This also recovers fixed-slot derivatives from a
moving frame without presupposing differentiability of the tensor.
-/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold BigOperators

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
variable {n : ℕ} {x : M} {D : Set 𝕜} {t : 𝕜}

/-- The chain rule for a time-dependent covariant tensor on moving arguments. -/
theorem tensor0S_apply_hasDerivWithinAt
    {T : 𝕜 → Tensor0SSpace n I x} {Tdot : Tensor0SSpace n I x}
    (hT : HasDerivWithinAt T Tdot D t)
    {v : Fin n → 𝕜 → TangentSpace I x} {v' : Fin n → TangentSpace I x}
    (hv : ∀ i, HasDerivWithinAt (v i) (v' i) D t) :
    HasDerivWithinAt (fun r => T r (fun i => v i r))
      (Tdot (fun i => v i t) + ∑ i, T t (Function.update (fun j => v j t) i (v' i))) D t := by
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) n x
  have h := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hT
  exact h.continuousMultilinearMap_apply hv

theorem tensor0S_apply_hasDerivAt
    {T : 𝕜 → Tensor0SSpace n I x} {Tdot : Tensor0SSpace n I x}
    (hT : HasDerivAt T Tdot t)
    {v : Fin n → 𝕜 → TangentSpace I x} {v' : Fin n → TangentSpace I x}
    (hv : ∀ i, HasDerivAt (v i) (v' i) t) :
    HasDerivAt (fun r => T r (fun i => v i r))
      (Tdot (fun i => v i t) + ∑ i, T t (Function.update (fun j => v j t) i (v' i))) t :=
  hasDerivWithinAt_univ.mp (tensor0S_apply_hasDerivWithinAt (Tdot := Tdot)
    hT.hasFDerivAt.hasFDerivWithinAt (v := v) (v' := v') fun i => (hv i).hasDerivWithinAt)

theorem tensor0S_eval_hasDerivWithinAt
    {T : 𝕜 → Tensor0SSpace n I x} {Tdot : Tensor0SSpace n I x}
    (hT : HasDerivWithinAt T Tdot D t) (v : Fin n → TangentSpace I x) :
    HasDerivWithinAt (fun r => T r v) (Tdot v) D t := by
  have hz (i : Fin n) : T t (Function.update v i 0) = 0 :=
    (T t).map_coord_zero i (Function.update_self _ _ _)
  simpa only [hz, Finset.sum_const_zero, add_zero] using!
    tensor0S_apply_hasDerivWithinAt hT (v := fun i _ => v i)
      (v' := fun _ => 0) (fun i => hasDerivWithinAt_const t D (v i))

theorem tensor0S_eval_hasDerivAt
    {T : 𝕜 → Tensor0SSpace n I x} {Tdot : Tensor0SSpace n I x}
    (hT : HasDerivAt T Tdot t) (v : Fin n → TangentSpace I x) :
    HasDerivAt (fun r => T r v) (Tdot v) t :=
  hasDerivWithinAt_univ.mp (tensor0S_eval_hasDerivWithinAt (Tdot := Tdot) hT.hasFDerivAt.hasFDerivWithinAt v)

theorem tensor0S_eval_hasDerivWithinAt_of_components [CompleteSpace 𝕜] {A : Type*} [Finite A]
    (basis : Module.Basis A 𝕜 (TangentSpace I x))
    (T : 𝕜 → Tensor0SSpace n I x) (Tdot : Tensor0SSpace n I x)
    (hT : ∀ slots : Fin n → A, HasDerivWithinAt
      (fun r => T r (fun i => basis (slots i))) (Tdot (fun i => basis (slots i))) D t)
    (v : Fin n → TangentSpace I x) :
    HasDerivWithinAt (fun r => T r v) (Tdot v) D t := by
  exact tensor0S_eval_hasDerivWithinAt
    (tensor0S_hasDerivWithinAt_of_components basis (A := T) (A' := Tdot) hT) v

private theorem sub_mul_hasDerivWithinAt_of_continuousWithinAt
    {s : Set 𝕜} {f : 𝕜 → 𝕜}
    (hf : ContinuousWithinAt f s t) :
    HasDerivWithinAt (fun r : 𝕜 => (r - t) * f r) (f t) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht : Filter.Tendsto f (nhdsWithin t (s \ {t})) (nhds (f t)) :=
    hf.mono_left (nhdsWithin_mono t Set.sdiff_subset)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrt : r ≠ t := hr.2
  have hsub : r - t ≠ 0 := sub_ne_zero.mpr hrt
  simp only [slope, sub_self, zero_mul, vsub_eq_sub, sub_zero, smul_eq_mul]
  field_simp [hsub]

/-- First variation of all slots, with only weak continuity of the tensor. -/
theorem tensor0S_affine_correction_hasDerivWithinAt
    (T : 𝕜 → Tensor0SSpace n I x)
    (hT : ∀ v, ContinuousWithinAt (fun r => T r v) D t)
    (X Y : Fin n → TangentSpace I x) :
    HasDerivWithinAt (fun r => T r (fun i => X i + (r - t) • Y i) - T r X)
      (∑ i, T t (Function.update X i (Y i))) D t := by
  let move (S : Finset (Fin n)) (r : 𝕜) (v : Fin n → TangentSpace I x) :=
    fun i => if i ∈ S then v i + (r - t) • Y i else v i
  have aux (S : Finset (Fin n)) (v : Fin n → TangentSpace I x) :
      HasDerivWithinAt (fun r => T r (move S r v) - T r v)
        (∑ i ∈ S, T t (Function.update v i (Y i))) D t := by
    induction S using Finset.induction_on generalizing v with
    | empty => simpa [move] using (hasDerivWithinAt_const t D (0 : 𝕜))
    | @insert i S hi ih =>
      let w := Function.update v i (Y i)
      have hc : ContinuousWithinAt (fun r => T r (move S r w)) D t := by
        simpa only [sub_add_cancel] using! (ih w).continuousWithinAt.fun_add (hT w)
      have hexp : (fun r => T r (move (insert i S) r v) - T r v) =
          fun r => T r (move S r v) - T r v + (r - t) * T r (move S r w) := by
        funext r
        have hs : move (insert i S) r v =
            Function.update (move S r v) i (v i + (r - t) • Y i) := by
          funext j
          by_cases hj : j = i <;> simp [move, hj]
        have hv : Function.update (move S r v) i (v i) = move S r v := by
          funext j
          by_cases hj : j = i <;> simp [move, hj, hi]
        have hw : Function.update (move S r v) i (Y i) = move S r w := by
          funext j
          by_cases hj : j = i <;> simp [move, hj, hi, w]
        rw [hs, (T r).map_update_add, (T r).map_update_smul, hv, hw, smul_eq_mul]
        exact add_sub_right_comm _ _ _
      rw [hexp, Finset.sum_insert hi, add_comm]
      simpa [move, w] using! (ih v).fun_add (sub_mul_hasDerivWithinAt_of_continuousWithinAt hc)
  simpa [move] using aux Finset.univ X

end DifferentialGeometry.Tensor0SBundle
