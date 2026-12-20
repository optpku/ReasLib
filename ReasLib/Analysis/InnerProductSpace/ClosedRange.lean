/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.OperatorBounds
public import Mathlib.Data.List.TFAE
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The closed range theorem for real Hilbert spaces

For a bounded linear operator `T` between real Hilbert spaces, closedness of
the range of `T`, of its adjoint `T†`, and of `T ∘L T†` are equivalent.
They also characterize the existence of a uniform positive lower bound
`α * ‖x‖ ≤ ‖T x‖` on the orthogonal complement of the kernel of `T`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

universe u v

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- A bounded operator `T` between real Hilbert spaces has closed range if and only if
`‖T x‖` is bounded below by a uniform positive multiple of `‖x‖` on the orthogonal
complement of its kernel. -/
theorem isClosed_range_iff_exists_pos_le_norm_of_mem_orthogonal_ker (T : H →L[ℝ] K) :
    IsClosed (T.range : Set K) ↔ ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖ := by
  let S : T.kerᗮ →L[ℝ] K := T ∘L T.kerᗮ.subtypeL
  have h_range : Set.range S = (T.range : Set K) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x - T.ker.starProjection x, T.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
      have h_proj : T (T.ker.starProjection x) = 0 :=
        LinearMap.mem_ker.mp (T.ker.starProjection_apply_mem x)
      change T (x - T.ker.starProjection x) = T x
      rw [map_sub, h_proj, sub_zero]
  have h_inj : Function.Injective S := by
    intro x y hxy
    have h_zero : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h_mem : ((x - y : T.kerᗮ) : H) ∈ T.ker := LinearMap.mem_ker.mpr h_zero
    exact sub_eq_zero.mp
      ((T.ker.mem_left_iff_eq_zero_of_disjoint T.ker.orthogonal_disjoint).mp h_mem)
  rw [← h_range, S.isClosed_range_iff_antilipschitz_of_injective h_inj]
  constructor
  · rintro ⟨C, hC⟩
    have h_pos : 0 < (C : ℝ) + 1 := add_pos_of_nonneg_of_pos C.coe_nonneg zero_lt_one
    refine ⟨((C : ℝ) + 1)⁻¹, inv_pos.mpr h_pos, fun x hx ↦ ?_⟩
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ h_pos).2
    calc
      ‖x‖ ≤ (C : ℝ) * ‖T x‖ := S.bound_of_antilipschitz hC ⟨x, hx⟩
      _ ≤ ‖T x‖ * ((C : ℝ) + 1) := by
        rw [mul_comm (C : ℝ)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  · rintro ⟨α, hα, h_bound⟩
    refine ⟨⟨α⁻¹, (inv_pos.mpr hα).le⟩, S.antilipschitz_of_bound fun x ↦ ?_⟩
    change ‖(x : H)‖ ≤ α⁻¹ * ‖T x‖
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hα).2 (by simpa only [mul_comm] using h_bound x x.property)

private theorem isClosed_range_adjoint_comp_of_isClosed_range (T : H →L[ℝ] K)
    (hT : IsClosed (T.range : Set K)) : IsClosed ((T† ∘L T).range : Set H) := by
  obtain ⟨α, hα, h_bound⟩ := (T.isClosed_range_iff_exists_pos_le_norm_of_mem_orthogonal_ker).mp hT
  apply ((T† ∘L T).isClosed_range_iff_exists_pos_le_norm_of_mem_orthogonal_ker).mpr
  refine ⟨α ^ 2, pow_pos hα 2, fun x hx ↦ ?_⟩
  rw [ker_adjoint_comp_self] at hx
  have h_normal := T.norm_apply_le_norm_adjoint_apply_div α x hα (h_bound x hx)
  calc
    α ^ 2 * ‖x‖ = (α * ‖x‖) * α := by rw [pow_two, mul_right_comm α α ‖x‖]
    _ ≤ ‖T x‖ * α := mul_le_mul_of_nonneg_right (h_bound x hx) hα.le
    _ ≤ ‖(T† ∘L T) x‖ := (le_div_iff₀ hα).mp h_normal

private theorem isClosed_range_adjoint_of_isClosed_range_adjoint_comp (T : H →L[ℝ] K)
    (h_normal : IsClosed ((T† ∘L T).range : Set H)) : IsClosed (T†.range : Set H) := by
  have h_closure : (T† ∘L T).range.topologicalClosure = T†.range.topologicalClosure :=
    calc
      (T† ∘L T).range.topologicalClosure = (T† ∘L T).kerᗮ := by
        simpa only [adjoint_comp, adjoint_adjoint] using (orthogonal_ker (T† ∘L T)).symm
      _ = T†.range.topologicalClosure := by rw [ker_adjoint_comp_self, orthogonal_ker]
  have h_eq : closure ((T† ∘L T).range : Set H) = closure (T†.range : Set H) :=
    congrArg (fun S : Submodule ℝ H ↦ (S : Set H)) h_closure
  rw [h_normal.closure_eq] at h_eq
  have h_subset : ((T† ∘L T).range : Set H) ⊆ (T†.range : Set H) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩
  have h_reverse : (T†.range : Set H) ⊆ ((T† ∘L T).range : Set H) := by
    rw [h_eq]
    exact subset_closure
  rwa [Set.Subset.antisymm h_subset h_reverse] at h_normal

private theorem isClosed_range_adjoint_of_isClosed_range (T : H →L[ℝ] K)
    (hT : IsClosed (T.range : Set K)) : IsClosed (T†.range : Set H) :=
  isClosed_range_adjoint_of_isClosed_range_adjoint_comp T
    (isClosed_range_adjoint_comp_of_isClosed_range T hT)

/-- A bounded operator between real Hilbert spaces has closed range if and only if its adjoint
has closed range. -/
theorem isClosed_range_iff_isClosed_range_adjoint (T : H →L[ℝ] K) :
    IsClosed (T.range : Set K) ↔ IsClosed (T†.range : Set H) := by
  refine ⟨isClosed_range_adjoint_of_isClosed_range T, fun h ↦ ?_⟩
  simpa only [adjoint_adjoint] using isClosed_range_adjoint_of_isClosed_range (T†) h

/-- For a bounded operator `T` between real Hilbert spaces, the range of `T ∘L T†` is closed
if and only if the range of `T` is closed. -/
theorem isClosed_range_comp_adjoint_iff (T : H →L[ℝ] K) :
    IsClosed ((T ∘L T†).range : Set K) ↔ IsClosed (T.range : Set K) := by
  constructor
  · intro h
    have h_normal : IsClosed (((T†)† ∘L T†).range : Set K) := by
      simpa only [adjoint_adjoint] using h
    simpa only [adjoint_adjoint] using
      isClosed_range_adjoint_of_isClosed_range_adjoint_comp (T†) h_normal
  · intro h
    have h_adj := (T.isClosed_range_iff_isClosed_range_adjoint).mp h
    simpa only [adjoint_adjoint] using isClosed_range_adjoint_comp_of_isClosed_range (T†) h_adj

/-- For a bounded operator `T` between real Hilbert spaces, closedness of the ranges of
`T`, `T†`, and `T ∘L T†` is equivalent to a uniform positive lower bound for `‖T x‖`
relative to `‖x‖` on the orthogonal complement of the kernel of `T`. -/
theorem tfae_closed_range (T : H →L[ℝ] K) :
    List.TFAE
      [IsClosed (T.range : Set K),
        IsClosed (T†.range : Set H),
        IsClosed ((T ∘L T†).range : Set K),
        ∃ α > 0, ∀ x ∈ T.kerᗮ, α * ‖x‖ ≤ ‖T x‖] := by
  apply List.tfae_of_forall (b := IsClosed (T.range : Set K))
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h <;> subst p
  · rfl
  · exact (T.isClosed_range_iff_isClosed_range_adjoint).symm
  · exact T.isClosed_range_comp_adjoint_iff
  · exact (T.isClosed_range_iff_exists_pos_le_norm_of_mem_orthogonal_ker).symm

end ContinuousLinearMap
