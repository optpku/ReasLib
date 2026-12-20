/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Linear perturbations of subdifferentials

Adding the finite linear function `y ↦ ⟪a, y⟫` to an extended-real function
preserves its effective domain and translates each algebraic subdifferential
by the functional represented by `a`. In particular, the perturbed
subdifferential contains zero exactly when the original vector subdifferential
contains `-a`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

noncomputable section
universe u v w

section
variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace InnerProductAffine

public section

/-- Adding the everywhere-finite linear perturbation `u ↦ ⟪a, u⟫` does not change the effective
domain. -/
@[simp] theorem mem_domain_perturbation_iff
    (h : E → EReal) (a u : E) :
    u ∈ effective_domain (fun v ↦ ((inner ℝ a v : ℝ) : EReal) + h v) ↔
      u ∈ effective_domain h := by
  constructor
  · intro hu
    have hu_ne_top : h u ≠ ⊤ := by
      intro hhu_top
      have hsum_top :
          ((inner ℝ a u : ℝ) : EReal) + h u = ⊤ := by
        simp [hhu_top, EReal.add_top_of_ne_bot, EReal.coe_ne_bot]
      exact hu.ne hsum_top
    exact lt_top_iff_ne_top.mpr hu_ne_top
  · intro hu
    simpa using EReal.add_lt_top (EReal.coe_ne_top (inner ℝ a u)) hu.ne

/-- Adding the finite linear term `y ↦ ⟪v, y⟫` shifts the algebraic subdifferential by its
dual functional. Subtracting that functional recovers a subgradient of the original function. -/
theorem mem_subdifferential_perturbation_iff
    (h : E → EReal) (v x : E) (η : Module.Dual ℝ E) :
    η ∈ subdifferential (fun y ↦ ((inner ℝ v y : ℝ) : EReal) + h y) x ↔
      η - (InnerProductSpace.toDualMap ℝ E v : Module.Dual ℝ E) ∈ subdifferential h x := by
  let ξ : Module.Dual ℝ E := InnerProductSpace.toDualMap ℝ E v
  have hsupport (y : E) :
      ((inner ℝ v x : ℝ) : EReal) + h x + (η (y - x) : EReal) ≤
          ((inner ℝ v y : ℝ) : EReal) + h y ↔
        h x + (((η - ξ) (y - x) : ℝ) : EReal) ≤ h y := by
    have hpair : (η - ξ) (y - x) + inner ℝ v y = inner ℝ v x + η (y - x) := by
      rw [LinearMap.sub_apply]
      change η (y - x) - inner ℝ v (y - x) + inner ℝ v y = inner ℝ v x + η (y - x)
      rw [inner_sub_right]
      ring
    have hleft :
        (h x + (((η - ξ) (y - x) : ℝ) : EReal)) + ((inner ℝ v y : ℝ) : EReal) =
          ((inner ℝ v x : ℝ) : EReal) + h x + (η (y - x) : EReal) := by
      rw [add_assoc, ← EReal.coe_add, hpair, EReal.coe_add]
      ac_rfl
    rw [← hleft, add_comm ((inner ℝ v y : ℝ) : EReal) (h y)]
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain,
    mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  constructor
  · rintro ⟨hx, hη⟩
    refine ⟨(mem_domain_perturbation_iff h v x).mp hx, ?_⟩
    intro y hy
    exact (hsupport y).mp (hη y ((mem_domain_perturbation_iff h v y).mpr hy))
  · rintro ⟨hx, hη⟩
    refine ⟨(mem_domain_perturbation_iff h v x).mpr hx, ?_⟩
    intro y hy
    exact (hsupport y).mpr (hη y ((mem_domain_perturbation_iff h v y).mp hy))

/-- Zero is a subgradient of the affine perturbation `u ↦ ⟪a, u⟫ + h(u)` at `x` exactly when
`-a` belongs to the Euclidean subdifferential of `h` at `x`. -/
theorem zero_mem_perturbation_iff
    (h : E → EReal) (a x : E) :
    (0 : Module.Dual ℝ E) ∈
        subdifferential (fun u ↦ ((inner ℝ a u : ℝ) : EReal) + h u) x ↔
      -a ∈ euclideanSubdifferential h x := by
  let perturbation : E → EReal := fun u ↦ ((inner ℝ a u : ℝ) : EReal) + h u
  rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  constructor
  · rintro ⟨hx, hzero⟩
    refine ⟨(mem_domain_perturbation_iff h a x).1 hx, ?_⟩
    intro y hy
    have hy_perturbation :
        y ∈ effective_domain perturbation :=
      (mem_domain_perturbation_iff h a y).2 hy
    have haux :
        h x + ((inner ℝ a x : ℝ) : EReal) ≤
          h y + ((inner ℝ a y : ℝ) : EReal) := by
      simpa [perturbation, add_assoc, add_left_comm, add_comm, ge_iff_le] using
        hzero y hy_perturbation
    have hstep :
        h x ≤ h y + ((inner ℝ a (y - x) : ℝ) : EReal) := by
      have hsub :
          h x ≤ (h y + ((inner ℝ a y : ℝ) : EReal)) - ((inner ℝ a x : ℝ) : EReal) := by
        exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
          (.inl (EReal.coe_ne_top _))).2 (by
            simpa [add_assoc, add_left_comm, add_comm] using haux)
      have hinner :
          -(((inner ℝ a x : ℝ) : EReal)) + ((inner ℝ a y : ℝ) : EReal) =
            ((inner ℝ a (y - x) : ℝ) : EReal) := by
        calc
          -(((inner ℝ a x : ℝ) : EReal)) + ((inner ℝ a y : ℝ) : EReal) =
              (((-inner ℝ a x : ℝ) + inner ℝ a y : ℝ) : EReal) := by
                rw [← EReal.coe_neg, EReal.coe_add]
          _ = ((inner ℝ a (y - x) : ℝ) : EReal) := by
                congr
                rw [inner_sub_right]
                ring
      simpa [sub_eq_add_neg, hinner, add_assoc, add_left_comm, add_comm] using hsub
    have hsub :
        h x - ((inner ℝ a (y - x) : ℝ) : EReal) ≤ h y :=
      EReal.sub_le_of_le_add' (by
        simpa [add_comm, add_left_comm, add_assoc] using hstep)
    simpa [ge_iff_le, InnerProductSpace.toDualMap_apply_apply, sub_eq_add_neg, inner_neg_left]
      using hsub
  · rintro ⟨hx, hsubgrad⟩
    refine ⟨(mem_domain_perturbation_iff h a x).2 hx, ?_⟩
    intro y hy
    have hy_h : y ∈ effective_domain h :=
      (mem_domain_perturbation_iff h a y).1 hy
    have hsub :
        h x - ((inner ℝ a (y - x) : ℝ) : EReal) ≤ h y := by
      simpa [ge_iff_le, InnerProductSpace.toDualMap_apply_apply, sub_eq_add_neg, inner_neg_left]
        using hsubgrad y hy_h
    have hstep :
        h x ≤ h y + ((inner ℝ a (y - x) : ℝ) : EReal) := by
      exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))).1 hsub
    have haux :
        h x + ((inner ℝ a x : ℝ) : EReal) ≤
          h y + ((inner ℝ a y : ℝ) : EReal) := by
      have hbase :
          h x + ((inner ℝ a x : ℝ) : EReal) ≤
            (h y + ((inner ℝ a (y - x) : ℝ) : EReal)) +
              ((inner ℝ a x : ℝ) : EReal) := by
        simpa [add_assoc, add_left_comm, add_comm] using
          add_le_add_right hstep (((inner ℝ a x : ℝ) : EReal))
      have hinner :
          ((inner ℝ a (y - x) : ℝ) : EReal) + ((inner ℝ a x : ℝ) : EReal) =
            ((inner ℝ a y : ℝ) : EReal) := by
        calc
          ((inner ℝ a (y - x) : ℝ) : EReal) + ((inner ℝ a x : ℝ) : EReal) =
              (((inner ℝ a (y - x) : ℝ) + inner ℝ a x : ℝ) : EReal) := by
                rw [EReal.coe_add]
          _ = ((inner ℝ a y : ℝ) : EReal) := by
                congr
                rw [inner_sub_right]
                ring
      calc
        h x + ((inner ℝ a x : ℝ) : EReal) ≤
            (h y + ((inner ℝ a (y - x) : ℝ) : EReal)) +
              ((inner ℝ a x : ℝ) : EReal) := hbase
        _ = h y + ((inner ℝ a y : ℝ) : EReal) := by
          rw [add_assoc, hinner]
    simpa [perturbation, add_assoc, add_left_comm, add_comm, ge_iff_le] using haux


end

end InnerProductAffine
