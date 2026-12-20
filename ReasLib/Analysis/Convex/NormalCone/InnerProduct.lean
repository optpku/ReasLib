/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import ReasLib.Analysis.Convex.InnerPolarCone
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Convex.Cone.Local

/-!
# Normal cones in real inner product spaces

A vector is normal at a point of a set if it pairs nonpositively with
every feasible displacement. Equivalently, it belongs to the polar cone
of the translated set. A nonzero normal gives a supporting hyperplane
through the point. Convex sets that agree near a common point have the
same normal cone there.

For a convex positive cone in a Hilbert space, its normal cone at a point
is the intersection of its nonpositive polar with the vectors orthogonal
to that point. For an affine subspace, it is the orthogonal complement of
the subspace's direction.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapters 6 and 17.
-/

@[expose] public section

open scoped InnerProductSpace Pointwise

universe u

namespace Set

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The normal cone to `C` at `x ∈ C` consists of the vectors whose extended-real
inner-product supremum on `C - x` is nonpositive. It is empty when `x ∉ C`. -/
noncomputable def normalCone (C : Set H) (x : H) : Set H :=
  {u : H | x ∈ C ∧ SupportFunction.support_function_primal (C - ({x} : Set H)) u ≤ 0}

/-- A vector belongs to the normal cone to `C` at `x` exactly when `x ∈ C` and its inner
product with every displacement `z - x` from `x` to a point `z ∈ C` is nonpositive. -/
theorem mem_normalCone_iff {C : Set H} {x u : H} :
    u ∈ normalCone C x ↔ x ∈ C ∧ ∀ z ∈ C, inner ℝ (z - x) u ≤ 0 := by
  change (x ∈ C ∧ SupportFunction.support_function_primal (C - ({x} : Set H)) u ≤ 0) ↔ _
  rw [SupportFunction.support_function_primal_apply_eq_sSup]
  constructor
  · rintro ⟨hx, hsup⟩
    refine ⟨hx, fun z hz ↦ EReal.coe_nonpos.mp ?_⟩
    have hmem : z - x ∈ C - ({x} : Set H) :=
      Set.sub_mem_sub hz (Set.mem_singleton x)
    have hImage : (inner ℝ (z - x) u : EReal) ∈
        (fun v : H ↦ (inner ℝ v u : EReal)) '' (C - ({x} : Set H)) :=
      ⟨z - x, hmem, rfl⟩
    exact (le_sSup hImage).trans hsup
  · rintro ⟨hx, hinner⟩
    refine ⟨hx, sSup_le ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz, y, hy, rfl⟩ := Set.mem_sub.mp hv
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact EReal.coe_nonpos.mpr (hinner z hz)

/-- Two convex sets in a real inner-product space have the same normal cone at a common
point `x` if they agree on an open ball of positive radius centered at `x`. -/
theorem normalCone_eq_of_convex_inter_ball_eq {C D : Set H} {x : H}
    (hC : Convex ℝ C) (hD : Convex ℝ D) (hx : x ∈ C ∩ D)
    (hlocal : ∃ ε : ℝ, 0 < ε ∧ C ∩ Metric.ball x ε = D ∩ Metric.ball x ε) :
    normalCone C x = normalCone D x := by
  have hcone := hC.cone_sub_singleton_eq_of_inter_ball_eq hD hx hlocal
  ext u
  have mem_iff {A : Set H} (hA : Convex ℝ A) (hxA : x ∈ A) :
      u ∈ normalCone A x ↔ ∀ v ∈ Set.cone (A - ({x} : Set H)), ⟪v, u⟫_ℝ ≤ 0 := by
    constructor
    · intro hu v hv
      obtain ⟨a, ha, hv⟩ :=
        (mem_cone_iff_exists_pos_smul_mem (hA.sub (convex_singleton x))).mp hv
      obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_sub.mp hw
      have hzx : z = x := Set.mem_singleton_iff.mp hz
      subst z
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ha.le ((mem_normalCone_iff.mp hu).2 y hy)
    · intro hu
      exact mem_normalCone_iff.mpr ⟨hxA, fun y hy ↦
        hu (y - x) (ConvexCone.subset_hull (Set.sub_mem_sub hy (Set.mem_singleton x)))⟩
  rw [mem_iff hC hx.1, mem_iff hD hx.2, hcone]

/-- At a point of `C`, the normal cone is the negative polar of `C - x`, given by the
nonpositive sublevel set of the primal support function of `C - x`. -/
theorem normalCone_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    normalCone C x =
      {u : H | SupportFunction.support_function_primal (C - ({x} : Set H)) u ≤ 0} := by
  ext u
  -- At a point of `C`, the defining conjunction reduces to the inner-supremum inequality.
  simp [normalCone, hx]

/-- At a point `x ∈ C`, the normal cone with zero removed is nonempty exactly when a
nonzero direction has nonpositive primal support on the translate `C - {x}`. -/
lemma normalCone_diff_singleton_ne_empty_iff {C : Set H} {x : H} (hx : x ∈ C) :
    normalCone C x \ ({0} : Set H) ≠ ∅ ↔
      ∃ u : H, u ≠ 0 ∧ SupportFunction.support_function_primal (C - ({x} : Set H)) u ≤ 0 := by
  constructor
  · intro hne
    -- Unpack the nonempty set difference into a concrete nonzero normal vector.
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hu' := (Set.mem_sdiff u).mp hu
    have hu_normal : SupportFunction.support_function_primal (C - ({x} : Set H)) u ≤ 0 := by
      rw [normalCone_of_mem hx] at hu'
      exact hu'.1
    have hu_ne : u ≠ 0 := by
      simpa using hu'.2
    exact ⟨u, hu_ne, hu_normal⟩
  · rintro ⟨u, hu_ne, hu_normal⟩
    -- Repackage the witness back into nonemptiness of the punctured normal cone.
    exact Set.nonempty_iff_ne_empty.mp <| by
      refine ⟨u, ?_⟩
      constructor
      · rw [normalCone_of_mem hx]
        exact hu_normal
      · simp [hu_ne]

/-- At a point `x` of a set `C` in a real inner product space, the normal cone is the
negative polar cone of the translate `C - {x}`. -/
theorem normalCone_eq_polarCone_translate_of_mem {C : Set H} {x : H} (hx : x ∈ C) :
    normalCone C x = (C - ({x} : Set H))ᵒ⊖ := by
  rw [normalCone_of_mem hx]
  ext u
  change SupportFunction.support_function_primal (C - ({x} : Set H)) u ≤ 0 ↔ _
  rw [mem_polarCone_iff, SupportFunction.support_function_primal_apply_eq_sSup]

/-- The normal cone is empty away from the set. -/
theorem normalCone_of_not_mem {C : Set H} {x : H} (hx : x ∉ C) :
    normalCone C x = ∅ := by
  ext u
  -- Away from `C`, the leading membership condition is false, so the cone is empty.
  simp [normalCone, hx]

/-- If every vector in the translate `K - {x}` of a positive cone at one of its points has
nonpositive inner product with `u`, then `x` is orthogonal to `u`. -/
theorem inner_eq_zero_of_forall_inner_sub_nonpos {K : Set H} (hK_cone : IsPositiveCone K)
    {x u : H} (hx : x ∈ K) (hsub : ∀ v ∈ K - ({x} : Set H), ⟪v, u⟫_ℝ ≤ 0) :
    ⟪x, u⟫_ℝ = 0 := by
  have hhalf_mem : (1 / 2 : ℝ) • x ∈ K :=
    hK_cone.smul_subset (by norm_num) (Set.smul_mem_smul_set hx)
  have htwo_mem : (2 : ℝ) • x ∈ K :=
    hK_cone.smul_subset (by norm_num) (Set.smul_mem_smul_set hx)
  -- The displacements from x to x/2 and 2x give opposite bounds.
  have hhalf := hsub _ (Set.sub_mem_sub hhalf_mem (Set.mem_singleton x))
  have htwo := hsub _ (Set.sub_mem_sub htwo_mem (Set.mem_singleton x))
  rw [inner_sub_left, real_inner_smul_left] at hhalf htwo
  linarith

/-- For a point `x` of a positive cone `K` in a real Hilbert space, the extended-real support
function of `K - {x}` is nonpositive in direction `u` exactly when `u` is in the negative polar
of `K` and is orthogonal to `x`. -/
theorem support_sub_singleton_nonpos_iff_mem_polar_inter_orthogonal [CompleteSpace H]
    {K : Set H} (hK_cone : IsPositiveCone K) {x u : H} (hx : x ∈ K) :
    SupportFunction.support_function_primal (K - ({x} : Set H)) u ≤ 0 ↔
      u ∈ (ProperCone.innerDual (-K) : Set H) ∩ orthogonalSet ({x} : Set H) := by
  rw [SupportFunction.support_function_primal_apply_eq_sSup]
  constructor
  · intro hsup
    have hsub : ∀ v ∈ K - ({x} : Set H), ⟪v, u⟫_ℝ ≤ 0 := by
      intro v hv
      have himage : (⟪v, u⟫_ℝ : EReal) ∈
          (fun w : H ↦ (⟪w, u⟫_ℝ : EReal)) '' (K - ({x} : Set H)) := ⟨v, hv, rfl⟩
      exact EReal.coe_nonpos.mp ((le_sSup himage).trans hsup)
    have horth := inner_eq_zero_of_forall_inner_sub_nonpos hK_cone hx hsub
    refine ⟨ProperCone.mem_innerDual_neg_iff.mpr ?_, mem_orthogonalSet.mpr ?_⟩
    · intro y hy
      have hy_sub := hsub _ (Set.sub_mem_sub hy (Set.mem_singleton x))
      simpa [inner_sub_left, horth] using hy_sub
    · intro y hy
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact horth
  · rintro ⟨hpolar, horth⟩
    have hx_zero := mem_orthogonalSet.mp horth x (Set.mem_singleton x)
    refine sSup_le ?_
    rintro _ ⟨v, hv, rfl⟩
    rcases Set.mem_sub.mp hv with ⟨y, hy, z, hz, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hz
    apply EReal.coe_nonpos.mpr
    simpa [inner_sub_left, hx_zero] using ProperCone.mem_innerDual_neg_iff.mp hpolar y hy

/-- At a point `x` of a convex positive cone `K` in a real Hilbert space, the normal cone is the
intersection of the negative polar of `K` and the orthogonal set of `{x}`. -/
theorem normalCone_eq_innerDual_neg_inter_orthogonalSet [CompleteSpace H]
    {K : Set H} (hK_cone : IsPositiveCone K) (_hK_convex : Convex ℝ K) {x : H} (hx : x ∈ K) :
    normalCone K x = (ProperCone.innerDual (-K) : Set H) ∩ orthogonalSet ({x} : Set H) := by
  rw [normalCone_of_mem hx]
  ext u
  exact support_sub_singleton_nonpos_iff_mem_polar_inter_orthogonal hK_cone hx

end Set

namespace AffineSubspace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At a point of an affine subspace, its normal cone is the orthogonal complement of its
direction, the parallel linear subspace given by differences of points of the affine subspace. -/
theorem normalCone_eq_orthogonal_direction
    (C : AffineSubspace ℝ H) {x : H} (hx : x ∈ (C : Set H)) :
    Set.normalCone (C : Set H) x = (C.directionᗮ : Set H) := by
  have htranslate : (C : Set H) - ({x} : Set H) = (C.direction : Set H) := by
    rw [coe_direction_eq_vsub_set_right hx]
    ext v
    constructor
    · intro hv
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_sub.mp hv
      have hzx : z = x := Set.mem_singleton_iff.mp hz
      exact ⟨y, hy, by simp [vsub_eq_sub, hzx]⟩
    · rintro ⟨y, hy, rfl⟩
      change y -ᵥ x ∈ (C : Set H) - ({x} : Set H)
      rw [vsub_eq_sub]
      exact Set.sub_mem_sub hy (Set.mem_singleton x)
  rw [Set.normalCone_of_mem hx, htranslate]
  rw [← Submodule.polarCone_eq_orthogonal C.direction]
  ext u
  rw [Set.mem_polarCone_iff]
  change SupportFunction.support_function_primal (C.direction : Set H) u ≤ 0 ↔ _
  rw [SupportFunction.support_function_primal_apply_eq_sSup]

end AffineSubspace
