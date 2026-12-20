/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar
public import ReasLib.Analysis.Convex.RecessionCone.Halfspace
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Recession cones and lineality of unit polars

For a set containing the origin and described by unit upper bounds on
linear functionals, a direction is a recession direction exactly when
every defining functional is nonpositive on it. The two-sided recession
directions are the common kernel of the defining functionals, equivalently
the coannihilator of their span.

The recession directions of the unit polar of a set are the functionals
nonpositive on the original set. The span of the two-sided recession
directions of the polar is the dual annihilator of the original set's span.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

public section

open scoped Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `C` is given as `{x | ∀ φ ∈ Cpolar, φ x ≤ 1}`, then its recession cone is exactly the set of
directions on which every `φ ∈ Cpolar` is nonpositive. -/
lemma Set.rayRecessionCone_eq_of_dual_le_one
    {C : Set E} {Cpolar : Set (Module.Dual ℝ E)}
    (hbipolar : {x : E | ∀ φ ∈ Cpolar, φ x ≤ 1} = C) (hC0 : (0 : E) ∈ C) :
    Set.rayRecessionCone ℝ C = {y : E | ∀ φ ∈ Cpolar, φ y ≤ 0} := by
  rw [← hbipolar] at hC0 ⊢
  have h := Set.rayRecessionCone_eq_of_linear_le
    (fun φ : Cpolar => (φ : Module.Dual ℝ E)) (fun _ => 1)
    (by
      refine ⟨0, ?_⟩
      intro φ
      exact hC0 φ φ.property)
  simpa only [SetCoe.forall] using h

/-- For a set presented by unit upper bounds on a family of linear functionals, its two-sided
recession directions are exactly the vectors annihilated by every defining functional. -/
lemma Set.neg_rayRecessionCone_inter_eq_of_dual_le_one
    {C : Set E} {Cpolar : Set (Module.Dual ℝ E)}
    (hbipolar : {x : E | ∀ φ ∈ Cpolar, φ x ≤ 1} = C) (hC0 : (0 : E) ∈ C) :
    (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C = {y : E | ∀ φ ∈ Cpolar, φ y = 0} := by
  classical
  have hrec :
      Set.rayRecessionCone ℝ C = {y : E | ∀ φ ∈ Cpolar, φ y ≤ 0} :=
    Set.rayRecessionCone_eq_of_dual_le_one (E := E) (C := C) (Cpolar := Cpolar)
      hbipolar hC0
  ext y
  constructor
  · rintro ⟨hyneg, hypos⟩
    have hypos' : ∀ φ ∈ Cpolar, φ y ≤ 0 := by
      have : y ∈ {y : E | ∀ φ ∈ Cpolar, φ y ≤ 0} := by simpa [hrec] using hypos
      simpa [Set.mem_ofPred_eq] using this
    have hyneg' : ∀ φ ∈ Cpolar, φ (-y) ≤ 0 := by
      have hyneg' : (-y) ∈ Set.rayRecessionCone ℝ C := by simpa using hyneg
      have : (-y) ∈ {y : E | ∀ φ ∈ Cpolar, φ y ≤ 0} := by simpa [hrec] using hyneg'
      simpa [Set.mem_ofPred_eq] using this
    -- Combine `φ y ≤ 0` and `φ (-y) ≤ 0` to get `φ y = 0`.
    show ∀ φ ∈ Cpolar, φ y = 0
    intro φ hφ
    have hle : φ y ≤ 0 := hypos' φ hφ
    have hge : 0 ≤ φ y := by
      have : φ (-y) ≤ 0 := hyneg' φ hφ
      have : -(φ y) ≤ 0 := by simpa [map_neg] using this
      exact (neg_nonpos).1 this
    exact le_antisymm hle hge
  · intro hy0
    have hypos' : ∀ φ ∈ Cpolar, φ y ≤ 0 := by
      intro φ hφ
      exact le_of_eq (hy0 φ hφ)
    have hyneg' : ∀ φ ∈ Cpolar, φ (-y) ≤ 0 := by
      intro φ hφ
      have : φ y = 0 := hy0 φ hφ
      simp [map_neg, this]
    have hypos : y ∈ Set.rayRecessionCone ℝ C := by
      have : y ∈ {y : E | ∀ φ ∈ Cpolar, φ y ≤ 0} := by
        simpa [Set.mem_ofPred_eq] using hypos'
      simpa [hrec] using this
    have hyneg : (-y) ∈ Set.rayRecessionCone ℝ C := by
      have : (-y) ∈ {y : E | ∀ φ ∈ Cpolar, φ y ≤ 0} := by
        simpa [Set.mem_ofPred_eq] using hyneg'
      simpa [hrec] using this
    exact ⟨by simpa using hyneg, hypos⟩

/-- For `C` presented by unit upper bounds on `Cpolar`, the lineality subspace of `C` (spanned by `(-rec C) ∩ rec C`)
is the dual coannihilator of the span of `Cpolar`. -/
lemma Submodule.dualCoannihilator_span_eq_span_lineality
    {C : Set E} {Cpolar : Set (Module.Dual ℝ E)}
    (hbipolar : {x : E | ∀ φ ∈ Cpolar, φ x ≤ 1} = C) (hC0 : (0 : E) ∈ C) :
    (Submodule.span ℝ Cpolar).dualCoannihilator =
        Submodule.span ℝ ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C) := by
  classical
  have hlin :
      (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C = {y : E | ∀ φ ∈ Cpolar, φ y = 0} :=
    Set.neg_rayRecessionCone_inter_eq_of_dual_le_one (E := E) (C := C)
      (Cpolar := Cpolar) hbipolar hC0
  ext x
  constructor
  · intro hx
    have hx0 : ∀ φ ∈ Cpolar, φ x = 0 := by
      have hx' : x ∈ ((Submodule.span ℝ Cpolar).dualCoannihilator : Set E) := hx
      simpa [Submodule.coe_dualCoannihilator_span] using hx'
    have hxlin : x ∈ (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C := by
      have : x ∈ {y : E | ∀ φ ∈ Cpolar, φ y = 0} := by
        simpa [Set.mem_ofPred_eq] using hx0
      simpa [hlin] using this
    exact Submodule.subset_span hxlin
  · intro hx
    -- It suffices to check the defining equations on the generators.
    have hsub :
        (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C ⊆
          ((Submodule.span ℝ Cpolar).dualCoannihilator : Set E) := by
      intro z hz
      have hz0 : ∀ φ ∈ Cpolar, φ z = 0 := by
        have : z ∈ {y : E | ∀ φ ∈ Cpolar, φ y = 0} := by simpa [hlin] using hz
        simpa [Set.mem_ofPred_eq] using this
      -- Turn `∀ φ ∈ Cpolar, φ z = 0` into membership in the coannihilator.
      simpa [Submodule.coe_dualCoannihilator_span] using hz0
    exact (Submodule.span_le.2 hsub) hx

/-- If `Cpolar = polar C` and `0 ∈ Cpolar`, then recession directions in `Cpolar` are exactly the
functionals nonpositive on `C`. -/
lemma Set.rayRecessionCone_polar_eq
    {C : Set E} {Cpolar : Set (Module.Dual ℝ E)}
    (hpolar : Cpolar = polar (E := E) C) (hCpolar0 : (0 : Module.Dual ℝ E) ∈ Cpolar) :
    Set.rayRecessionCone ℝ Cpolar = {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 0} := by
  have hhalf : Cpolar = {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 1} := by
    rw [hpolar]
    exact Set.ext fun _ => mem_polar_iff
  rw [hhalf] at hCpolar0 ⊢
  have h := Set.rayRecessionCone_eq_of_linear_le
    (fun x : C => LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ) x.val) (fun _ => 1)
    (by
      refine ⟨0, ?_⟩
      intro x
      exact hCpolar0 x x.property)
  simpa only [SetCoe.forall, LinearMap.applyₗ_apply_apply] using h

/-- If `Cpolar = polar C` and `0 ∈ Cpolar`, then the two-sided recession directions in `Cpolar`
are exactly the functionals vanishing on `C`. -/
lemma Set.neg_rayRecessionCone_polar_inter_eq
    {C : Set E} {Cpolar : Set (Module.Dual ℝ E)}
    (hpolar : Cpolar = polar (E := E) C) (hCpolar0 : (0 : Module.Dual ℝ E) ∈ Cpolar) :
    (-Set.rayRecessionCone ℝ Cpolar) ∩ Set.rayRecessionCone ℝ Cpolar =
        {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x = 0} := by
  classical
  have hrec :
      Set.rayRecessionCone ℝ Cpolar = {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 0} :=
    Set.rayRecessionCone_polar_eq (E := E) (C := C)
      (Cpolar := Cpolar) hpolar hCpolar0
  ext ψ
  constructor
  · rintro ⟨hneg, hpos⟩
    have hpos' : ∀ x ∈ C, ψ x ≤ 0 := by
      have : ψ ∈ {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 0} := by simpa [hrec] using hpos
      simpa [Set.mem_ofPred_eq] using this
    have hneg' : ∀ x ∈ C, (-ψ) x ≤ 0 := by
      have hneg_mem : (-ψ) ∈ Set.rayRecessionCone ℝ Cpolar := by simpa using hneg
      have : (-ψ) ∈ {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 0} := by simpa [hrec] using hneg_mem
      simpa [Set.mem_ofPred_eq] using this
    refine Set.mem_ofPred.2 ?_
    intro x hxC
    have hle : ψ x ≤ 0 := hpos' x hxC
    have hge : 0 ≤ ψ x := by
      have : (-ψ) x ≤ 0 := hneg' x hxC
      have : -(ψ x) ≤ 0 := by simpa using this
      exact (neg_nonpos).1 this
    exact le_antisymm hle hge
  · intro hψ0
    have hpos' : ∀ x ∈ C, ψ x ≤ 0 := by
      intro x hxC
      exact le_of_eq (hψ0 x hxC)
    have hneg' : ∀ x ∈ C, (-ψ) x ≤ 0 := by
      intro x hxC
      have : ψ x = 0 := hψ0 x hxC
      simp [this]
    have hpos : ψ ∈ Set.rayRecessionCone ℝ Cpolar := by
      have : ψ ∈ {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 0} := by
        simpa [Set.mem_ofPred_eq] using hpos'
      simpa [hrec] using this
    have hneg_mem : (-ψ) ∈ Set.rayRecessionCone ℝ Cpolar := by
      have : (-ψ) ∈ {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x ≤ 0} := by
        simpa [Set.mem_ofPred_eq] using hneg'
      simpa [hrec] using this
    exact ⟨by simpa using hneg_mem, hpos⟩

/-- If `Cpolar = polar C` and `0 ∈ Cpolar`, the dual annihilator of the span of `C`
is the span of the two-sided recession directions of `Cpolar`. -/
lemma Submodule.dualAnnihilator_span_eq_span_polar_lineality
    {C : Set E} {Cpolar : Set (Module.Dual ℝ E)}
    (hpolar : Cpolar = polar (E := E) C) (hCpolar0 : (0 : Module.Dual ℝ E) ∈ Cpolar) :
    (Submodule.span ℝ C).dualAnnihilator =
        Submodule.span ℝ ((-Set.rayRecessionCone ℝ Cpolar) ∩ Set.rayRecessionCone ℝ Cpolar) := by
  classical
  have hlin :
      (-Set.rayRecessionCone ℝ Cpolar) ∩ Set.rayRecessionCone ℝ Cpolar =
          {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x = 0} :=
    Set.neg_rayRecessionCone_polar_inter_eq (E := E) (C := C) (Cpolar := Cpolar)
      hpolar hCpolar0
  refine le_antisymm ?_ ?_
  · intro ψ hψ
    have hker : C ⊆ LinearMap.ker ψ := by
      change ψ ∈ ((Submodule.span ℝ C).dualAnnihilator : Set (Module.Dual ℝ E)) at hψ
      simpa only [Submodule.coe_dualAnnihilator_span, Set.mem_ofPred_eq] using hψ
    have hψ0 : ∀ x ∈ C, ψ x = 0 := by
      intro x hxC
      have : x ∈ LinearMap.ker ψ := hker hxC
      simpa [LinearMap.mem_ker] using this
    have hmem : ψ ∈ (-Set.rayRecessionCone ℝ Cpolar) ∩ Set.rayRecessionCone ℝ Cpolar := by
      have : ψ ∈ {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x = 0} := by
        simpa [Set.mem_ofPred_eq] using hψ0
      simpa [hlin] using this
    exact Submodule.subset_span hmem
  · refine Submodule.span_le.2 ?_
    intro ψ hψ
    have hψ0 : ∀ x ∈ C, ψ x = 0 := by
      have : ψ ∈ {ψ : Module.Dual ℝ E | ∀ x ∈ C, ψ x = 0} := by simpa [hlin] using hψ
      simpa [Set.mem_ofPred_eq] using this
    have hker : C ⊆ LinearMap.ker ψ := by
      intro x hxC
      have hx0 : ψ x = 0 := hψ0 x hxC
      simp [LinearMap.mem_ker, hx0]
    change ψ ∈ ((Submodule.span ℝ C).dualAnnihilator : Set (Module.Dual ℝ E))
    simpa only [Submodule.coe_dualAnnihilator_span, Set.mem_ofPred_eq] using hker

/-- Orthogonality relation (dual direction): the span of the lineality subspace of `polar C`
is the dual annihilator of `span C`. -/
theorem Set.span_lineality_polar_eq_dualAnnihilator_span {C : Set E} :
    Submodule.span ℝ
          ((-Set.rayRecessionCone ℝ (polar (E := E) C)) ∩ Set.rayRecessionCone ℝ (polar (E := E) C)) =
        (Submodule.span ℝ C).dualAnnihilator := by
  exact
    (Submodule.dualAnnihilator_span_eq_span_polar_lineality (E := E) (C := C)
        (Cpolar := polar (E := E) C) (hpolar := rfl)
        (hCpolar0 := (convex_polar_and_zero_mem (E := E) (C := C)).2)).symm
