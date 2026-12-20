/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import ReasLib.Data.EReal.SMul
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Convex
import ReasLib.Data.EReal.Supremum

/-!
# Convexity of coordinate extrema

Coordinate projections and their extended-real supremum are convex on a
finite real product. The coordinate supremum is positively homogeneous,
with value −∞ for an empty index type. The real supremum of the absolute
coordinate values equals the sup norm on a finite product and is therefore
convex, with value zero for the empty product.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 5.
-/

public section

/-- A real coordinate projection, coerced to the extended reals, is convex on the
whole coordinate space. -/
theorem convexFunctionOn_coord {n : ℕ} (j : Fin n) :
    ConvexFunctionOn Set.univ (fun x => (x j : EReal)) :=
  convexFunctionOn_of_convexOn_real ((LinearMap.proj j).convexOn convex_univ)

/-- The extended-real supremum of the coordinates is convex on the whole coordinate
space. For an empty index type, the supremum is bottom. -/
theorem convexFunctionOn_iSup_coord {n : ℕ} :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fun x => ⨆ j, (x j : EReal)) :=
  convexFunctionOn_iSup (f := fun (j : Fin n) x => (x j : EReal)) convexFunctionOn_coord

/-- The supremum of the coordinates of a scaled vector is the supremum of the
extended-real products of the scalar with its coordinates. -/
private theorem maxComponent_smul_rewrite {ι : Type*} (x : ι → ℝ) (t : ℝ) :
    (⨆ j, ((t • x) j : EReal)) = ⨆ j, (t : EReal) * (x j : EReal) := by
  apply iSup_congr
  intro j
  simp [smul_eq_mul, EReal.coe_mul]

/-- The extended-real supremum of the coordinates commutes with multiplication by any
strictly positive real scalar, even when the index type is empty. -/
theorem positivelyHomogeneous_iSup_coord {ι : Type*} :
    PositivelyHomogeneous (fun x : ι → ℝ => ⨆ j, (x j : EReal)) := by
  intro x t ht
  change (⨆ j, ((t • x) j : EReal)) = t • (⨆ j, (x j : EReal))
  rw [EReal.real_smul_def, maxComponent_smul_rewrite]
  simpa only [sSup_range] using erealPosMul_sSup_range t ht (fun j => (x j : EReal))

/-- The sup norm on a finite real product equals the real supremum of its absolute
coordinate values, with both sides zero for an empty index type. -/
theorem pi_norm_eq_sSup_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖x‖ = sSup (Set.range fun j => |x j|) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
      have hrange : Set.range (fun j => |x j|) = ∅ := Set.range_eq_empty_iff.mpr h
      have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr h
      simp [Pi.norm_def, hrange, huniv]
  | inr h =>
      let S := Set.range (fun j => |x j|)
      have hbdd : BddAbove S := (Set.finite_range _).bddAbove
      obtain ⟨j⟩ := h
      have hnonneg : 0 ≤ sSup S := (abs_nonneg (x j)).trans (le_csSup hbdd ⟨j, rfl⟩)
      apply le_antisymm
      · exact (pi_norm_le_iff_of_nonneg hnonneg).2 fun i => by
          rw [Real.norm_eq_abs]
          exact le_csSup hbdd ⟨i, rfl⟩
      · refine csSup_le ⟨|x j|, j, rfl⟩ ?_
        rintro _ ⟨i, rfl⟩
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- The supremum of the absolute coordinate values is convex on the whole finite real
product, including the empty product. -/
theorem convexOn_sSup_abs_coord {ι : Type*} [Fintype ι] :
    ConvexOn ℝ (Set.univ : Set (ι → ℝ)) (fun x => sSup (Set.range fun j => |x j|)) := by
  simpa only [← pi_norm_eq_sSup_abs] using (convexOn_univ_norm (E := ι → ℝ))
