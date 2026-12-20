/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regularized inverses of bounded positive operators

For a positive operator A, the bounded inverses of 1 + n A converge strongly to zero
on the closure of the range of A. Multiplying the inverses by n gives a sequence
of approximate inverses. Neither compactness nor a choice of eigenvectors is needed.
-/

@[expose] public noncomputable section

open Filter SubtypeFirmness
open scoped Topology InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 X : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]

variable (A : X →L[𝕜] X)

/-- The inverse of 1 + n A for positive A. -/
def scaledResolvent (n : ℕ) : X →L[𝕜] X :=
  Ring.inverse (1 + (n : 𝕜) • A)

/-- The regularized inverse at scale 1/n, extended by zero at n = 0. -/
def regularizedInverse (n : ℕ) : X →L[𝕜] X :=
  (n : 𝕜) • A.scaledResolvent n

namespace IsPositive

variable {A} (hA : A.IsPositive)
include hA

omit [CompleteSpace X] in
private theorem le_inner_one_add (n : ℕ) (x : X) :
    ‖x‖ ^ 2 ≤ RCLike.re ⟪(1 + (n : 𝕜) • A) x, x⟫_𝕜 := by
  change ‖x‖ ^ 2 ≤ RCLike.re ⟪x + (n : 𝕜) • A x, x⟫_𝕜
  rw [inner_add_left, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, inner_smul_left, map_add, RCLike.ofReal_re, map_natCast,
    ← RCLike.ofReal_natCast, RCLike.re_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hA.re_inner_nonneg_left x))

theorem isUnit_one_add_natCast_smul (n : ℕ) : IsUnit (1 + (n : 𝕜) • A) := by
  refine isUnit_of_forall_le_norm_inner_map _ (c := 1) one_pos fun x => ?_
  rw [NNReal.coe_one, mul_one]
  exact (hA.le_inner_one_add n x).trans (RCLike.re_le_norm _)

theorem comp_regularizedInverse (n : ℕ) :
    A.comp (A.regularizedInverse n) = 1 - A.scaledResolvent n := by
  have h : (1 + (n : 𝕜) • A) * A.scaledResolvent n = 1 :=
    Ring.mul_inverse_cancel _ (hA.isUnit_one_add_natCast_smul n)
  rw [add_mul, one_mul, smul_mul_assoc] at h
  ext x
  rw [regularizedInverse, comp_apply, smul_apply, map_smul]
  have he := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  rw [← he]
  rfl

theorem regularizedInverse_comp (n : ℕ) :
    (A.regularizedInverse n).comp A = 1 - A.scaledResolvent n := by
  have h : A.scaledResolvent n * (1 + (n : 𝕜) • A) = 1 :=
    Ring.inverse_mul_cancel _ (hA.isUnit_one_add_natCast_smul n)
  rw [mul_add, mul_one, mul_smul_comm] at h
  rw [regularizedInverse, smul_comp, eq_sub_iff_add_eq, add_comm]
  exact h

theorem norm_sq_scaledResolvent_le (n : ℕ) (x : X) :
    ‖A.scaledResolvent n x‖ ^ 2 ≤ RCLike.re ⟪x, A.scaledResolvent n x⟫_𝕜 := by
  have h : (1 + (n : 𝕜) • A) * A.scaledResolvent n = 1 :=
    Ring.mul_inverse_cancel _ (hA.isUnit_one_add_natCast_smul n)
  simpa only [← mul_apply_eq_comp, h] using!
    hA.le_inner_one_add n (A.scaledResolvent n x)

theorem norm_scaledResolvent_le (n : ℕ) (x : X) : ‖A.scaledResolvent n x‖ ≤ ‖x‖ := by
  have h := (hA.norm_sq_scaledResolvent_le n x).trans
    ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  nlinarith [norm_nonneg x]

theorem norm_residual_scaledResolvent_le (n : ℕ) (x : X) :
    ‖(1 - A.scaledResolvent n) x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg x)
  change ‖x - A.scaledResolvent n x‖ ^ 2 ≤ _
  rw [norm_sub_sq (𝕜 := 𝕜)]
  linarith [hA.norm_sq_scaledResolvent_le n x, sq_nonneg ‖A.scaledResolvent n x‖]

theorem tendsto_scaledResolvent_of_mem_closure (x : X) (hx : x ∈ closure (Set.range A)) :
    Tendsto (fun n => A.scaledResolvent n x) atTop (𝓝 0) := by
  have he : Equicontinuous (fun n : ℕ => ⇑(A.scaledResolvent n)) :=
    Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun y z n => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact hA.norm_scaledResolvent_le n _
  refine closure_minimal (t := {x | Tendsto (fun n => A.scaledResolvent n x) atTop (𝓝 0)})
    ?_ (he.isClosed_setOfPred_tendsto continuous_const) hx
  rintro _ ⟨y, rfl⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat ‖y‖)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
  have h := hA.norm_residual_scaledResolvent_le n y
  rwa [← hA.regularizedInverse_comp, comp_apply, regularizedInverse, smul_apply,
    norm_smul, RCLike.norm_natCast] at h

theorem tendsto_scaledResolvent (hd : DenseRange A) (x : X) :
    Tendsto (fun n => A.scaledResolvent n x) atTop (𝓝 0) :=
  hA.tendsto_scaledResolvent_of_mem_closure x (hd x)

theorem tendsto_residual_scaledResolvent (hd : DenseRange A) (x : X) :
    Tendsto (fun n => (1 - A.scaledResolvent n) x) atTop (𝓝 x) := by
  simpa only [sub_zero] using! (tendsto_const_nhds (x := x)).sub (hA.tendsto_scaledResolvent hd x)

end IsPositive

theorem IsPositive.firmlyNonexpansive_scaledResolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H} (hB : B.IsPositive) (n : ℕ) :
    FirmlyNonexpansive (B.scaledResolvent n) :=
  (firmlyNonexpansive_iff_norm_sq_le_inner_apply _).mpr (hB.norm_sq_scaledResolvent_le n)

end ContinuousLinearMap
