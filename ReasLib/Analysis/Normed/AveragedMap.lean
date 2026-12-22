/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Choose
import ReasLib.Analysis.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Averaged maps

An averaged map is a convex combination of the identity and a nonexpansive map
with weight strictly between zero and one. The module characterizes averagedness
by the nonexpansiveness of an affine transform and shows that a contraction with
positive Lipschitz constant `ρ < 1` is averaged with parameter `(ρ + 1) / 2`.
Relaxation rescales the averaging parameter, and a finite convex combination
of averaged maps in a real inner product space averages their parameters with
the same weights.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 4.
-/

universe u

@[expose] public section

/-- For a map on a subset, the Lipschitz bound with constant one is equivalent
to the pairwise norm inequality in the ambient space. -/
protected lemma LipschitzWith.one_iff_norm_sub_le_subtype
    {H : Type u} [NormedAddCommGroup H] {D : Set H} {T : D → H} :
    LipschitzWith 1 T ↔ ∀ x y : D, ‖T x - T y‖ ≤ ‖(x : H) - y‖ := by
  constructor
  · intro hT x y
    -- Convert the ambient metric bound into the norm estimate on `H`.
    simpa [Subtype.dist_eq, dist_eq_norm] using hT.dist_le_mul x y
  · intro hT
    -- Repackage the pointwise norm control as a Lipschitz estimate.
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using hT x y

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : Set H}

/-- A map `T : D → H` is averaged with constant `α` when `α ∈ ]0, 1[` and
there is a nonexpansive map `R : D → H` such that `T = (1 - α) Id + α R`. -/
def AveragedWith (α : ℝ) (T : D → H) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ R : D → H, LipschitzWith 1 R ∧
      T = fun x : D ↦ (1 - α) • (x : H) + α • R x

/-- An `α`-averaged map has averaging parameter `α ∈ ]0, 1[`. -/
theorem AveragedWith.mem_Ioo {α : ℝ} {T : D → H} (hT : AveragedWith α T) :
    α ∈ Set.Ioo (0 : ℝ) 1 :=
  hT.1

/-- A map is `α`-averaged exactly when `α ∈ ]0, 1[` and it is the affine combination of the
inclusion of `D` into `H` with a nonexpansive companion map. -/
theorem averagedWith_iff {α : ℝ} {T : D → H} :
    AveragedWith α T ↔
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∃ R : D → H, LipschitzWith 1 R ∧
          T = fun x : D ↦ (1 - α) • (x : H) + α • R x := by
  rfl

/-- An averaged map from a subset of a real normed space is nonexpansive. -/
theorem lipschitzWith_one_of_averagedWith {α : ℝ} {T : D → H}
    (hT : AveragedWith α T) : LipschitzWith 1 T := by
  rcases averagedWith_iff.mp hT with ⟨hα, R, hR, hT_eq⟩
  have hα_nonneg : 0 ≤ α := hα.1.le
  have h_one_sub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hRxy : ‖R x - R y‖ ≤ ‖(x : H) - y‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hR.dist_le_mul x y
  have hxy : T x - T y = (1 - α) • ((x : H) - y) + α • (R x - R y) := by
    rw [congrFun hT_eq x, congrFun hT_eq y]
    simp only [smul_sub]
    exact add_sub_add_comm ..
  simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
    calc
      ‖T x - T y‖ = ‖(1 - α) • ((x : H) - y) + α • (R x - R y)‖ := by rw [hxy]
      _ ≤ ‖(1 - α) • ((x : H) - y)‖ + ‖α • (R x - R y)‖ := norm_add_le _ _
      _ = (1 - α) * ‖(x : H) - y‖ + α * ‖R x - R y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h_one_sub_nonneg,
          abs_of_nonneg hα_nonneg]
      _ ≤ (1 - α) * ‖(x : H) - y‖ + α * ‖(x : H) - y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hRxy hα_nonneg)
      _ = ‖(x : H) - y‖ := by ring

/-- A self-map is `α`-averaged when it is `α`-averaged on the whole space. -/
def Averaged (α : ℝ) (T : H → H) : Prop :=
  AveragedWith α (fun x : (Set.univ : Set H) ↦ T x)

/-- Unfolding `Averaged` recovers the whole-space restriction formulation. -/
@[simp] theorem averaged_iff_averagedWith_univ {α : ℝ} {T : H → H} :
    Averaged α T ↔ AveragedWith α (fun x : (Set.univ : Set H) ↦ T x) := by
  rfl

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-- For `α ∈ (0, 1)`, a map is `α`-averaged exactly when its inverse affine
companion `x ↦ (1 - 1 / α) • x + (1 / α) • T x` is nonexpansive. -/
theorem averagedWith_iff_lipschitz_transform
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {T : D → H} :
    AveragedWith α T ↔
      LipschitzWith 1 (fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • T x) := by
  let S : D → H := fun x : D ↦ (1 - 1 / α) • (x : H) + (1 / α) • T x
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  constructor
  · intro hT
    rcases averagedWith_iff.mp hT with ⟨_, R, hR, hTR⟩
    have hSR : S = R := by
      funext x
      dsimp [S]
      rw [congrFun hTR x]
      calc
        (1 - 1 / α) • (x : H) + (1 / α) • ((1 - α) • (x : H) + α • R x)
            = (1 - 1 / α) • (x : H) +
                (((1 / α) * (1 - α)) • (x : H) + ((1 / α) * α) • R x) := by
            rw [smul_add, smul_smul, smul_smul]
        _ = ((1 - 1 / α) + (1 / α) * (1 - α)) • (x : H) + ((1 / α) * α) • R x := by
            rw [← add_assoc, ← add_smul]
        _ = R x := by
            have hleft : (1 - 1 / α) + (1 / α) * (1 - α) = 0 := by
              field_simp [hα0]
              ring
            have hright : (1 / α) * α = 1 := by
              field_simp [hα0]
            rw [hleft, hright]
            simp
    change LipschitzWith 1 S
    rw [hSR]
    exact hR
  · intro hS
    have hTS : T = fun x : D ↦ (1 - α) • (x : H) + α • S x := by
      funext x
      symm
      calc
        (1 - α) • (x : H) + α • S x
            = (1 - α) • (x : H) + α • ((1 - 1 / α) • (x : H) + (1 / α) • T x) := rfl
        _ = (1 - α) • (x : H) + ((α * (1 - 1 / α)) • (x : H) + (α * (1 / α)) • T x) := by
            rw [smul_add, smul_smul, smul_smul]
        _ = ((1 - α) + α * (1 - 1 / α)) • (x : H) + (α * (1 / α)) • T x := by
            rw [← add_assoc, ← add_smul]
        _ = T x := by
            have hleft : (1 - α) + α * (1 - 1 / α) = 0 := by
              field_simp [hα0]
              ring
            have hright : α * (1 / α) = 1 := by
              field_simp [hα0]
            rw [hleft, hright]
            simp
    exact averagedWith_iff.mpr ⟨hα, S, hS, hTS⟩

end

section

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : Set H}

/-- The affine companion of `T` at `ρ` sends `x` to
`((ρ - 1) / (ρ + 1)) • (x : H) + (2 / (ρ + 1)) • T x`. -/
private noncomputable def lipschitz_lt_one_companion (ρ : ℝ) (T : D → H) : D → H :=
  fun x ↦ ((ρ - 1) / (ρ + 1)) • (x : H) + (2 / (ρ + 1)) • T x

private lemma companion_coefficient_simplifications {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    |(ρ - 1) / (ρ + 1)| = (1 - ρ) / (ρ + 1) ∧
      |(2 : ℝ) / (ρ + 1)| = 2 / (ρ + 1) ∧
        ((1 - ρ) / (ρ + 1) + (2 * ρ) / (ρ + 1) = 1) := by
  have hden : 0 < ρ + 1 := by
    linarith [hρ.1]
  have hnum_nonpos : ρ - 1 ≤ 0 := by
    linarith [hρ.2]
  have hfrac_nonpos : (ρ - 1) / (ρ + 1) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos hden.le
  have htwo_nonneg : 0 ≤ (2 : ℝ) / (ρ + 1) := by
    exact div_nonneg (by norm_num) hden.le
  refine ⟨?_, ?_, ?_⟩
  · calc
      |(ρ - 1) / (ρ + 1)| = -((ρ - 1) / (ρ + 1)) := abs_of_nonpos hfrac_nonpos
      _ = (1 - ρ) / (ρ + 1) := by
        field_simp [hden.ne']
        ring
  · exact abs_of_nonneg htwo_nonneg
  · field_simp [hden.ne']
    ring

private lemma companion_difference_eq {ρ : ℝ} {T : D → H} (x y : D) :
    lipschitz_lt_one_companion ρ T x - lipschitz_lt_one_companion ρ T y =
      ((ρ - 1) / (ρ + 1)) • ((x : H) - y) + (2 / (ρ + 1)) • (T x - T y) := by
  simp only [lipschitz_lt_one_companion, smul_sub]
  exact add_sub_add_comm ..

private lemma companion_pairwise_nonexpansive {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {T : D → H}
    (hT : LipschitzWith (Real.toNNReal ρ) T) :
    ∀ x y : D,
      ‖lipschitz_lt_one_companion ρ T x - lipschitz_lt_one_companion ρ T y‖ ≤ ‖(x : H) - y‖ := by
  intro x y
  rcases companion_coefficient_simplifications hρ with ⟨habs₁, habs₂, hsum⟩
  have hden : 0 < ρ + 1 := by
    linarith [hρ.1]
  have htwo_nonneg : 0 ≤ (2 : ℝ) / (ρ + 1) := by
    exact div_nonneg (by norm_num) hden.le
  have hTxy : ‖T x - T y‖ ≤ ρ * ‖(x : H) - y‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal ρ hρ.1.le] using
      hT.dist_le_mul x y
  rw [companion_difference_eq]
  calc
    ‖((ρ - 1) / (ρ + 1)) • ((x : H) - y) + (2 / (ρ + 1)) • (T x - T y)‖
      ≤ ‖((ρ - 1) / (ρ + 1)) • ((x : H) - y)‖ + ‖(2 / (ρ + 1)) • (T x - T y)‖ :=
        norm_add_le _ _
    _ = ‖(ρ - 1) / (ρ + 1)‖ * ‖(x : H) - y‖ + ‖(2 : ℝ) / (ρ + 1)‖ * ‖T x - T y‖ := by
      rw [norm_smul, norm_smul]
    _ = |(ρ - 1) / (ρ + 1)| * ‖(x : H) - y‖ + |(2 : ℝ) / (ρ + 1)| * ‖T x - T y‖ := by
      simp only [Real.norm_eq_abs]
    _ = ((1 - ρ) / (ρ + 1)) * ‖(x : H) - y‖ + (2 / (ρ + 1)) * ‖T x - T y‖ := by
      rw [habs₁, habs₂]
    _ ≤ ((1 - ρ) / (ρ + 1)) * ‖(x : H) - y‖ + (2 / (ρ + 1)) * (ρ * ‖(x : H) - y‖) := by
      have hscaled :
          (2 / (ρ + 1)) * ‖T x - T y‖ ≤ (2 / (ρ + 1)) * (ρ * ‖(x : H) - y‖) := by
        exact mul_le_mul_of_nonneg_left hTxy htwo_nonneg
      exact add_le_add le_rfl hscaled
    _ = (((1 - ρ) / (ρ + 1)) + (2 * ρ) / (ρ + 1)) * ‖(x : H) - y‖ := by
      ring
    _ = ‖(x : H) - y‖ := by
      rw [hsum, one_mul]

private theorem companion_lipschitzWith_one {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {T : D → H}
    (hT : LipschitzWith (Real.toNNReal ρ) T) :
    LipschitzWith 1 (lipschitz_lt_one_companion ρ T) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [Subtype.dist_eq, dist_eq_norm] using companion_pairwise_nonexpansive hρ hT x y

private lemma companion_affine_reconstruction {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {T : D → H} :
    T = fun x : D ↦
      (1 - ((ρ + 1) / 2 : ℝ)) • (x : H) +
        (((ρ + 1) / 2 : ℝ)) • lipschitz_lt_one_companion ρ T x := by
  ext x
  have hden : ρ + 1 ≠ 0 := by
    linarith [hρ.1]
  have hx :
      1 - ((ρ + 1) / 2 : ℝ) + ((ρ + 1) / 2 : ℝ) * ((ρ - 1) / (ρ + 1)) = 0 := by
    field_simp [hden]
    ring
  have hTx : ((ρ + 1) / 2 : ℝ) * (2 / (ρ + 1)) = 1 := by
    field_simp [hden]
  have hexpand :
      (1 - ((ρ + 1) / 2 : ℝ)) • (x : H) +
          (((ρ + 1) / 2 : ℝ)) • lipschitz_lt_one_companion ρ T x =
        (1 - ((ρ + 1) / 2 : ℝ) + ((ρ + 1) / 2 : ℝ) * ((ρ - 1) / (ρ + 1))) • (x : H) +
          (((ρ + 1) / 2 : ℝ) * (2 / (ρ + 1))) • T x := by
    dsimp only [lipschitz_lt_one_companion]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  calc
    T x = (0 : ℝ) • (x : H) + (1 : ℝ) • T x := by
      simp
    _ = (1 - ((ρ + 1) / 2 : ℝ) + ((ρ + 1) / 2 : ℝ) * ((ρ - 1) / (ρ + 1))) • (x : H) +
          (((ρ + 1) / 2 : ℝ) * (2 / (ρ + 1))) • T x := by
      simp [hx, hTx]
    _ = (1 - ((ρ + 1) / 2 : ℝ)) • (x : H) +
          (((ρ + 1) / 2 : ℝ)) • lipschitz_lt_one_companion ρ T x := by
      rw [hexpand]

private lemma averaged_parameter_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    (ρ + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩

-- Proof sketch: define the affine companion
-- `R x = ((ρ - 1) / (ρ + 1)) • x + (2 / (ρ + 1)) • T x`, show it is nonexpansive by the
-- `ρ`-Lipschitz estimate, and then rewrite `T` as
-- `(1 - (ρ + 1) / 2) Id + ((ρ + 1) / 2) R`.
/-- A `ρ`-Lipschitz map `T : D → H` from a subset of a real normed space is
`((ρ + 1) / 2)`-averaged when `0 < ρ < 1`. -/
public theorem averagedWith_of_lipschitzWith_lt_one {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {T : D → H}
    (hT : LipschitzWith (Real.toNNReal ρ) T) :
    AveragedWith ((ρ + 1) / 2 : ℝ) T := by
  refine averagedWith_iff.mpr ?_
  refine ⟨averaged_parameter_mem_Ioo hρ, lipschitz_lt_one_companion ρ T, ?_, ?_⟩
  · exact companion_lipschitzWith_one hρ hT
  · exact companion_affine_reconstruction hρ

end

section

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {D : Set H} {α lam : ℝ} {T : D → H}

/-- If `T = (1 - α) Id + α R`, the relaxation `(1 - lam) Id + lam T` has the
same affine companion `R` with coefficient `lam * α`. -/
private lemma relaxedMap_eq_affine {R : D → H}
    (hT : T = fun x : D ↦ (1 - α) • (x : H) + α • R x) :
    (fun x : D ↦ (1 - lam) • (x : H) + lam • T x) =
      fun x : D ↦ (1 - lam * α) • (x : H) + (lam * α) • R x := by
  ext x
  calc
    (1 - lam) • (x : H) + lam • T x
        = (1 - lam) • (x : H) + lam • ((1 - α) • (x : H) + α • R x) := by
          rw [congrFun hT x]
    _ = (1 - lam) • (x : H) + (lam * (1 - α)) • (x : H) + (lam * α) • R x := by
          rw [smul_add, smul_smul, smul_smul, add_assoc]
    _ = ((1 - lam) + lam * (1 - α)) • (x : H) + (lam * α) • R x := by
          rw [← add_smul]
    _ = (1 - lam * α) • (x : H) + (lam * α) • R x := by
          rw [show (1 - lam) + lam * (1 - α) = 1 - lam * α by ring]

/-- For `lam ≠ 0`, an affine representation of the relaxation with companion `R`
and coefficient `lam * α` gives an affine representation of `T` with the same companion
and coefficient `α`. -/
private lemma affine_of_relaxedMap_eq {R : D → H} (hlam0 : lam ≠ 0)
    (hS : (fun x : D ↦ (1 - lam) • (x : H) + lam • T x) =
      fun x : D ↦ (1 - lam * α) • (x : H) + (lam * α) • R x) :
    T = fun x : D ↦ (1 - α) • (x : H) + α • R x := by
  ext x
  have hx := congrFun hS x
  have hx' : (1 - lam) • (x : H) + lam • T x =
      (1 - lam) • (x : H) + lam • ((1 - α) • (x : H) + α • R x) := by
    calc
      (1 - lam) • (x : H) + lam • T x
          = (1 - lam * α) • (x : H) + (lam * α) • R x := hx
      _ = ((1 - lam) + lam * (1 - α)) • (x : H) + (lam * α) • R x := by
            rw [show (1 - lam) + lam * (1 - α) = 1 - lam * α by ring]
      _ = (1 - lam) • (x : H) + (lam * (1 - α)) • (x : H) + (lam * α) • R x := by
            rw [add_smul]
      _ = (1 - lam) • (x : H) + lam • ((1 - α) • (x : H) + α • R x) := by
            rw [smul_add, smul_smul, smul_smul, add_assoc]
  have hx'' : lam • T x = lam • ((1 - α) • (x : H) + α • R x) := by
    exact add_left_cancel hx'
  have hx''' := congrArg (fun y : H ↦ lam⁻¹ • y) hx''
  simpa [smul_smul, hlam0] using hx'''

-- Proof sketch: expand `AveragedWith α T` using the canonical affine-companion description,
-- substitute this identity into the relaxation `x ↦ (1 - λ) • x + λ • T x`, and simplify to
-- `(1 - λ * α) • Id + (λ * α) • R`; for the converse, solve the same affine identity for `T`.
/-- For `α ∈ (0, 1)` and `λ ∈ (0, 1 / α)`, a map `T` on a subset of a real normed
space is `α`-averaged if and only if its relaxation `x ↦ (1 - λ) • x + λ • T x`
is `(λ * α)`-averaged. -/
public theorem averagedWith_iff_relaxation
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlam : lam ∈ Set.Ioo (0 : ℝ) (1 / α)) :
    AveragedWith α T ↔
      AveragedWith (lam * α) (fun x : D ↦ (1 - lam) • (x : H) + lam • T x) := by
  have hlam_mul : lam * α ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hlam.1 hα.1, ?_⟩
    have hlt : lam * α < (1 / α) * α := by
      exact mul_lt_mul_of_pos_right hlam.2 hα.1
    have hα0 : α ≠ 0 := ne_of_gt hα.1
    simpa [div_eq_mul_inv, hα0] using hlt
  simp only [averagedWith_iff]
  constructor
  · rintro ⟨_, R, hR, hT⟩
    exact ⟨hlam_mul, R, hR, relaxedMap_eq_affine hT⟩
  · rintro ⟨_, R, hR, hS⟩
    exact ⟨hα, R, hR, affine_of_relaxedMap_eq (ne_of_gt hlam.1) hS⟩

end

open scoped BigOperators

universe v

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D : Set H} {I : Type v} [Fintype I]

/-- Each nonnegative coefficient `ω i * α i` divided by their positive total lies in
the closed unit interval. -/
private lemma normalized_companion_weights_mem_Icc (ω α : I → ℝ)
    (hω : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) (hαi : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1)
    (hα : (∑ i, ω i * α i) ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ i, (ω i * α i) / (∑ j, ω j * α j) ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  have hαbar_pos : 0 < ∑ j, ω j * α j := hα.1
  have hnum_nonneg : 0 ≤ ω i * α i := mul_nonneg (hω i).1 (hαi i).1.le
  have hnum_le :
      ω i * α i ≤ ∑ j, ω j * α j := by
    simpa using
      (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hω j).1 (hαi j).1.le)
        (by simp : i ∈ (Finset.univ : Finset I)))
  refine ⟨div_nonneg hnum_nonneg hαbar_pos.le, ?_⟩
  have hdiv_le :
      (ω i * α i) / (∑ j, ω j * α j) ≤
        (∑ j, ω j * α j) / (∑ j, ω j * α j) := by
    exact div_le_div_of_nonneg_right hnum_le hαbar_pos.le
  simpa [ne_of_gt hαbar_pos] using hdiv_le

/-- The weighted sum of affine combinations of the inclusion and companion maps has
coefficient `∑ i, ω i * α i` and companion given by the normalized weighted sum. -/
private lemma weighted_sum_affine_decomposition (ω α : I → ℝ) (T R : I → D → H)
    (hω_sum : ∑ i, ω i = 1)
    (hα : (∑ i, ω i * α i) ∈ Set.Ioo (0 : ℝ) 1)
    (hTR : ∀ i, T i = fun x : D ↦ (1 - α i) • (x : H) + α i • R i x) :
    (fun x : D ↦ ∑ i, ω i • T i x) =
      fun x : D ↦
        (1 - ∑ i, ω i * α i) • (x : H) +
          (∑ i, ω i * α i) •
            (∑ i, ((ω i * α i) / (∑ j, ω j * α j)) • R i x) := by
  let αbar : ℝ := ∑ i, ω i * α i
  have hαbar_pos : 0 < αbar := by
    simpa [αbar] using hα.1
  have hαbar_ne : αbar ≠ 0 := ne_of_gt hαbar_pos
  have hcoeff :
      ∑ i, ω i * (1 - α i) = 1 - αbar := by
    calc
      ∑ i, ω i * (1 - α i)
          = ∑ i, (ω i - ω i * α i) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, ω i) - ∑ i, ω i * α i := by
            rw [Finset.sum_sub_distrib]
      _ = 1 - αbar := by
            simp [hω_sum, αbar]
  -- Expand every `T i`, collect the identity part, and factor the companion part through `αbar`.
  funext x
  calc
    ∑ i, ω i • T i x
        = ∑ i, ω i • ((1 - α i) • (x : H) + α i • R i x) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [congrFun (hTR i) x]
    _ = ∑ i, ((ω i * (1 - α i)) • (x : H) + (ω i * α i) • R i x) := by
          refine Finset.sum_congr rfl fun i _ ↦ by
            rw [smul_add, ← mul_smul, ← mul_smul]
    _ = (∑ i, (ω i * (1 - α i)) • (x : H)) + ∑ i, (ω i * α i) • R i x := by
          rw [Finset.sum_add_distrib]
    _ = (∑ i, ω i * (1 - α i)) • (x : H) + ∑ i, (ω i * α i) • R i x := by
          rw [Finset.sum_smul]
    _ = (1 - αbar) • (x : H) + ∑ i, (ω i * α i) • R i x := by
          rw [hcoeff]
    _ = (1 - αbar) • (x : H) +
          αbar • (∑ i, ((ω i * α i) / αbar) • R i x) := by
          congr 1
          have hcomp :
              αbar • (∑ i, ((ω i * α i) / αbar) • R i x) =
                ∑ i, (ω i * α i) • R i x := by
            calc
              αbar • (∑ i, ((ω i * α i) / αbar) • R i x)
                  = ∑ i, (αbar * ((ω i * α i) / αbar)) • R i x := by
                      rw [Finset.smul_sum]
                      refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
              _ = ∑ i, (ω i * α i) • R i x := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    congr 1
                    field_simp [hαbar_ne]
          exact hcomp.symm
    _ = (1 - ∑ i, ω i * α i) • (x : H) +
          (∑ i, ω i * α i) •
            (∑ i, ((ω i * α i) / (∑ j, ω j * α j)) • R i x) := by
          rfl

-- Proof sketch: for each `i`, write `T i = (1 - α i) Id + α i R i` with `R i` nonexpansive.
-- Set `α := ∑ i, ω i * α i` and define `R := ∑ i, (ω i * α i / α) • R i`. The coefficients of `R`
-- are nonnegative and sum to `1`, so `R` is nonexpansive by the convex-combination result for
-- nonexpansive maps. Expanding the weighted sum of the `T i` then gives
-- `∑ i, ω i • T i = (1 - α) Id + α R`.
/-- A finite convex combination of `α i`-averaged operators on a subset of a real inner
product space is averaged with parameter `∑ i, ω i * α i`. -/
public theorem averagedWith_weightedSum (ω α : I → ℝ) (T : I → D → H)
    (hω : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) (hω_sum : ∑ i, ω i = 1)
    (hT : ∀ i, AveragedWith (α i) (T i)) :
    AveragedWith (∑ i, ω i * α i) (fun x : D ↦ ∑ i, ω i • T i x) := by
  have hαi : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ (hT i).mem_Ioo
  have hαbar : (∑ i, ω i * α i) ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using
      (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1).sum_mem
        (fun i _ ↦ (hω i).1) hω_sum (fun i _ ↦ hαi i)
  -- Write each `T i` with its nonexpansive affine companion.
  have hT' :
      ∀ i, ∃ R : D → H, LipschitzWith 1 R ∧
        T i = fun x : D ↦ (1 - α i) • (x : H) + α i • R x := by
    intro i
    exact (averagedWith_iff.mp (hT i)).2
  choose R hR hTR using hT'
  let β : I → ℝ := fun i ↦ (ω i * α i) / (∑ j, ω j * α j)
  let S : D → H := fun x ↦ ∑ i, β i • R i x
  have hβ : ∀ i, β i ∈ Set.Icc (0 : ℝ) 1 :=
    normalized_companion_weights_mem_Icc ω α hω hαi hαbar
  have hβ_sum : ∑ i, β i = 1 := by
    -- The normalized companion coefficients sum to one.
    dsimp only [β]
    rw [← Finset.sum_div, div_self (ne_of_gt hαbar.1)]
  have hS_lipschitz : LipschitzWith 1 S := by
    -- A convex combination of nonexpansive companions stays nonexpansive.
    exact LipschitzWith.convex_sum β R hR (fun i ↦ (hβ i).1) hβ_sum
  -- Regroup the weighted affine expansions using the normalized companion.
  refine averagedWith_iff.mpr ⟨hαbar, S, hS_lipschitz, ?_⟩
  exact weighted_sum_affine_decomposition ω α T R hω_sum hαbar hTR

end
