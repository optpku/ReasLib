/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar.Bipolar
public import ReasLib.Analysis.Convex.Topology
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.NormNum

/-!
# Boundedness and interior for unit polars

For a closed convex set containing the origin in a finite-dimensional
Hausdorff real locally convex space, the unit polar is pointwise bounded
exactly when the origin lies in the interior of the original set. In the
other direction, the set is pointwise bounded under evaluation by the
algebraic dual exactly when the origin lies in the interior of the polar
for the weak topology induced by evaluation.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

public section

open scoped Pointwise Topology
open Metric

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a closed convex set containing zero in a finite-dimensional Hausdorff real locally
convex space, pointwise boundedness of its polar is equivalent to the origin lying in the
interior of the set. Pointwise boundedness of the set under evaluation by the dual is
equivalent to the origin lying in the weak interior of the polar. -/
theorem polar_isBounded_iff_zero_mem_interior_and_dual
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [FiniteDimensional ℝ E] [T2Space E] {C : Set E}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hC0 : (0 : E) ∈ C) :
    (@Bornology.IsBounded (Module.Dual ℝ E)
          (Bornology.induced (fun φ : Module.Dual ℝ E => fun x : E => φ x))
          (polar (E := E) C) ↔ (0 : E) ∈ interior C) ∧
      (@Bornology.IsBounded E
          (Bornology.induced (fun x : E => fun φ : Module.Dual ℝ E => φ x)) C ↔
        (0 : Module.Dual.WeakEval E) ∈ @interior (Module.Dual.WeakEval E) (WeakBilin.instTopologicalSpace _) (polar C)) := by
  classical
  -- Bipolar identity for `C`, used to move between bounds on `polar C` and membership in scalings of `C`.
  have hbip : {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} = C :=
    section14_bipolar_eq_of_closed_convex (E := E) hCclosed hCconv hC0

  -- Translate `0 ∈ interior C` into the absorbency-style scaling property.
  have hC0int_iff :
      (0 : E) ∈ interior C ↔ ∀ y : E, ∃ ε : ℝ, 0 < ε ∧ ε • y ∈ C :=
    section14_zero_mem_interior_iff_forall_exists_pos_smul_mem (E := E) (C := C) hCconv

  -- Boundedness of a set of functionals in the induced bornology is exactly pointwise boundedness.
  have hpolar_bdd :
      @Bornology.IsBounded (Module.Dual ℝ E)
          (Bornology.induced (fun φ : Module.Dual ℝ E => fun x : E => φ x))
          (polar (E := E) C) ↔
        ∀ x : E, Bornology.IsBounded ((fun φ : Module.Dual ℝ E => φ x) '' polar (E := E) C) := by
    -- Unfold induced bornology and use boundedness in `Π x, ℝ`.
    have :
        Bornology.IsBounded ((fun φ : Module.Dual ℝ E => fun x : E => φ x) '' polar (E := E) C) ↔
          ∀ x : E,
            Bornology.IsBounded
              (Function.eval x ''
                ((fun φ : Module.Dual ℝ E => fun x : E => φ x) '' polar (E := E) C)) := by
      simpa using
        (Bornology.forall_isBounded_image_eval_iff
          (s := (fun φ : Module.Dual ℝ E => fun x : E => φ x) '' polar (E := E) C)).symm
    -- Simplify the evaluation images.
    have :
        Bornology.IsBounded ((fun φ : Module.Dual ℝ E => fun x : E => φ x) '' polar (E := E) C) ↔
          ∀ x : E, Bornology.IsBounded ((fun φ : Module.Dual ℝ E => φ x) '' polar (E := E) C) := by
      simpa [Set.image_image] using this
    -- Move from the induced bornology on `Module.Dual` to the image set in `E → ℝ`.
    simpa using (Bornology.isBounded_induced (f := fun φ : Module.Dual ℝ E => fun x : E => φ x)
      (s := polar (E := E) C)).trans this

  -- Boundedness of `C` in the induced bornology is exactly boundedness of all linear images `φ '' C`.
  have hC_bdd :
      @Bornology.IsBounded E
          (Bornology.induced (fun x : E => fun φ : Module.Dual ℝ E => φ x)) C ↔
        ∀ φ : Module.Dual ℝ E, Bornology.IsBounded (φ '' C) := by
    have :
        Bornology.IsBounded ((fun x : E => fun φ : Module.Dual ℝ E => φ x) '' C) ↔
          ∀ φ : Module.Dual ℝ E,
            Bornology.IsBounded
              (Function.eval φ '' ((fun x : E => fun φ : Module.Dual ℝ E => φ x) '' C)) := by
      simpa using
        (Bornology.forall_isBounded_image_eval_iff
          (s := (fun x : E => fun φ : Module.Dual ℝ E => φ x) '' C)).symm
    have :
        Bornology.IsBounded ((fun x : E => fun φ : Module.Dual ℝ E => φ x) '' C) ↔
          ∀ φ : Module.Dual ℝ E, Bornology.IsBounded (φ '' C) := by
      simpa [Set.image_image] using this
    simpa using
      (Bornology.isBounded_induced (f := fun x : E => fun φ : Module.Dual ℝ E => φ x) (s := C)).trans
        this

  refine ⟨?_, ?_⟩
  · -- `polar C` bounded ↔ `0 ∈ interior C`.
    constructor
    · intro hbd
      -- From pointwise boundedness of `polar C`, show every `y` can be scaled into `C`.
      have hscale : ∀ y : E, ∃ ε : ℝ, 0 < ε ∧ ε • y ∈ C := by
        intro y
        have hybd : Bornology.IsBounded ((fun φ : Module.Dual ℝ E => φ y) '' polar (E := E) C) :=
          (hpolar_bdd.1 hbd) y
        rcases hybd.exists_pos_norm_le with ⟨R, hRpos, hR⟩
        set r : ℝ := max 1 R
        have hrpos : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
        have hall : ∀ φ ∈ polar (E := E) C, φ y ≤ r := by
          intro φ hφ
          have hnorm : ‖φ y‖ ≤ R := hR (φ y) ⟨φ, hφ, rfl⟩
          have hleR : φ y ≤ R := by
            have : |φ y| ≤ R := by simpa [Real.norm_eq_abs] using hnorm
            exact le_trans (le_abs_self (φ y)) this
          exact le_trans hleR (le_trans (le_max_right 1 R) (le_rfl))
        have hy_mem : y ∈ r • C :=
          (mem_smul_iff_forall_polar_le (E := E) (C := C) hbip (r := r) hrpos
              (x := y)).2
            hall
        have hr0 : r ≠ 0 := ne_of_gt hrpos
        have hyC : (1 / r) • y ∈ C := by
          simpa only [one_div] using (Set.mem_smul_set_iff_inv_smul_mem₀ hr0 C y).1 hy_mem
        refine ⟨1 / r, one_div_pos.2 hrpos, ?_⟩
        simpa using hyC
      exact (hC0int_iff.2 hscale)
    · intro h0int
      -- From `0 ∈ interior C`, get scaling witnesses and deduce pointwise boundedness of `polar C`.
      have hscale : ∀ y : E, ∃ ε : ℝ, 0 < ε ∧ ε • y ∈ C := (hC0int_iff.1 h0int)
      have hpointwise :
          ∀ x : E, Bornology.IsBounded ((fun φ : Module.Dual ℝ E => φ x) '' polar (E := E) C) := by
        intro x
        rcases hscale x with ⟨ε₁, hε₁, hε₁x⟩
        rcases hscale (-x) with ⟨ε₂, hε₂, hε₂x⟩
        set r₁ : ℝ := 1 / ε₁
        set r₂ : ℝ := 1 / ε₂
        have hr₁ : 0 < r₁ := by simpa [r₁] using one_div_pos.2 hε₁
        have hr₂ : 0 < r₂ := by simpa [r₂] using one_div_pos.2 hε₂
        have hx_mem : x ∈ r₁ • C := by
          have hr₁0 : r₁ ≠ 0 := ne_of_gt hr₁
          have : (1 / r₁) • x ∈ C := by
            simpa [r₁] using hε₁x
          exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr₁0 C x).2 (by
            simpa only [one_div] using this)
        have hnx_mem : (-x) ∈ r₂ • C := by
          have hr₂0 : r₂ ≠ 0 := ne_of_gt hr₂
          have : (1 / r₂) • (-x) ∈ C := by
            simpa [r₂] using hε₂x
          exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr₂0 C (-x)).2 (by
            simpa only [one_div] using this)
        have hupper : ∀ φ ∈ polar (E := E) C, φ x ≤ r₁ :=
          (mem_smul_iff_forall_polar_le (E := E) (C := C) hbip (r := r₁) hr₁
                (x := x)).1
            hx_mem
        have hlower : ∀ φ ∈ polar (E := E) C, -(φ x) ≤ r₂ := by
          intro φ hφ
          have : φ (-x) ≤ r₂ :=
            (mem_smul_iff_forall_polar_le (E := E) (C := C) hbip (r := r₂) hr₂
                  (x := -x)).1
              hnx_mem φ hφ
          simpa using (by simpa using this : -(φ x) ≤ r₂)
        refine (isBounded_iff_forall_norm_le (s := (fun φ : Module.Dual ℝ E => φ x) '' polar (E := E) C)).2 ?_
        refine ⟨max r₁ r₂, ?_⟩
        rintro _ ⟨φ, hφ, rfl⟩
        have hle : φ x ≤ max r₁ r₂ := le_trans (hupper φ hφ) (le_max_left _ _)
        have hge : -max r₁ r₂ ≤ φ x := by
          have : -(φ x) ≤ max r₁ r₂ := le_trans (hlower φ hφ) (le_max_right _ _)
          -- Rewrite `-(φ x) ≤ ...` as `-... ≤ φ x`.
          have : -max r₁ r₂ ≤ φ x := by
            have := neg_le_neg this
            simpa [neg_neg] using this
          exact this
        have habs : |φ x| ≤ max r₁ r₂ := (abs_le).2 ⟨hge, hle⟩
        simpa [Real.norm_eq_abs] using habs
      exact hpolar_bdd.2 hpointwise
  · -- `C` bounded ↔ `0 ∈ interior (polar C)`.
    have hT2 : T2Space (Module.Dual.WeakEval E) := by
      refine (WeakBilin.isEmbedding (B := (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip) ?_).t2Space
      intro φ ψ h
      ext x
      exact LinearMap.congr_fun h x
    have hFinite : FiniteDimensional ℝ (Module.Dual.WeakEval E) :=
      inferInstanceAs (FiniteDimensional ℝ (Module.Dual ℝ E))
    have h0int_polar_iff :
        (0 : Module.Dual.WeakEval E) ∈ @interior (Module.Dual.WeakEval E) (WeakBilin.instTopologicalSpace _) (polar C) ↔
          ∀ ψ : Module.Dual ℝ E, ∃ ε : ℝ, 0 < ε ∧ ε • ψ ∈ polar C :=
      @section14_zero_mem_interior_iff_forall_exists_pos_smul_mem
        (Module.Dual.WeakEval E) _ _ _ _ _ hFinite hT2 (polar C) (convex_polar C)
    constructor
    · intro hbd
      have hpointwise : ∀ ψ : Module.Dual ℝ E, Bornology.IsBounded (ψ '' C) := (hC_bdd.1 hbd)
      refine (h0int_polar_iff.2 ?_)
      intro ψ
      rcases (hpointwise ψ).exists_pos_norm_le with ⟨R, hRpos, hR⟩
      set r : ℝ := max 1 R
      have hrpos : 0 < r := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
      have hall : ∀ x ∈ C, ψ x ≤ r := by
        intro x hx
        have hnorm : ‖ψ x‖ ≤ R := hR (ψ x) ⟨x, hx, rfl⟩
        have hleR : ψ x ≤ R := by
          have : |ψ x| ≤ R := by simpa [Real.norm_eq_abs] using hnorm
          exact le_trans (le_abs_self (ψ x)) this
        exact le_trans hleR (le_trans (le_max_right 1 R) (le_rfl))
      -- `ψ ∈ r • polar C`, hence `(1/r) • ψ ∈ polar C`.
      have hmem : ψ ∈ r • polar (E := E) C :=
        (mem_smul_polar_iff_forall_le (E := E) (C := C) (r := r) hrpos (φ := ψ)).2 hall
      rcases hmem with ⟨ψ', hψ', rfl⟩
      have hr0 : r ≠ 0 := ne_of_gt hrpos
      refine ⟨1 / r, one_div_pos.2 hrpos, ?_⟩
      simpa [smul_smul, div_eq_mul_inv, hr0]
    · intro h0int
      have hscale :
          ∀ ψ : Module.Dual ℝ E, ∃ ε : ℝ, 0 < ε ∧ ε • ψ ∈ polar (E := E) C :=
        (h0int_polar_iff.1 h0int)
      have hpointwise : ∀ ψ : Module.Dual ℝ E, Bornology.IsBounded (ψ '' C) := by
        intro ψ
        rcases hscale ψ with ⟨ε₁, hε₁, hε₁mem⟩
        rcases hscale (-ψ) with ⟨ε₂, hε₂, hε₂mem⟩
        set r₁ : ℝ := 1 / ε₁
        set r₂ : ℝ := 1 / ε₂
        have hr₁ : 0 < r₁ := by simpa [r₁] using one_div_pos.2 hε₁
        have hr₂ : 0 < r₂ := by simpa [r₂] using one_div_pos.2 hε₂
        have hupper : ∀ x ∈ C, ψ x ≤ r₁ := by
          -- `ε₁ • ψ ∈ polar C` implies `ψ ∈ (1/ε₁) • polar C`.
          have hr₁mem : ψ ∈ r₁ • polar (E := E) C := by
            refine ⟨ε₁ • ψ, hε₁mem, ?_⟩
            have hε₁0 : ε₁ ≠ 0 := ne_of_gt hε₁
            -- `ψ = (1/ε₁) • (ε₁ • ψ)`.
            simp [r₁, smul_smul, div_eq_mul_inv, hε₁0]
          exact
            (mem_smul_polar_iff_forall_le (E := E) (C := C) (r := r₁) hr₁ (φ := ψ)).1
              hr₁mem
        have hlower : ∀ x ∈ C, -(ψ x) ≤ r₂ := by
          have hr₂mem : (-ψ) ∈ r₂ • polar (E := E) C := by
            refine ⟨ε₂ • (-ψ), hε₂mem, ?_⟩
            have hε₂0 : ε₂ ≠ 0 := ne_of_gt hε₂
            simp [r₂, smul_smul, div_eq_mul_inv, hε₂0]
          have h' :
              ∀ x ∈ C, (-ψ) x ≤ r₂ :=
            (mem_smul_polar_iff_forall_le (E := E) (C := C) (r := r₂) hr₂ (φ := -ψ)).1
              hr₂mem
          intro x hx
          simpa using (h' x hx)
        refine (isBounded_iff_forall_norm_le (s := ψ '' C)).2 ?_
        refine ⟨max r₁ r₂, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hle : ψ x ≤ max r₁ r₂ := le_trans (hupper x hx) (le_max_left _ _)
        have hge : -max r₁ r₂ ≤ ψ x := by
          have : -(ψ x) ≤ max r₁ r₂ := le_trans (hlower x hx) (le_max_right _ _)
          have : -max r₁ r₂ ≤ ψ x := by
            have := neg_le_neg this
            simpa [neg_neg] using this
          exact this
        have habs : |ψ x| ≤ max r₁ r₂ := (abs_le).2 ⟨hge, hle⟩
        simpa [Real.norm_eq_abs] using habs
      exact hC_bdd.2 hpointwise
