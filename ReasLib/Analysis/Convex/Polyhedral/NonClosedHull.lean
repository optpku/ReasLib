/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
import ReasLib.Analysis.Convex.NonClosedHull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

/-!
# A nonclosed convex hull of polyhedra

The affine line with second coordinate one and the singleton origin are both
polyhedral. The convex hull of their union contains every point whose second
coordinate is strictly between zero and one, but meets the axis at height
zero only at the origin. This hull is nonclosed and therefore fails to be
polyhedral.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

public section

open scoped Matrix

namespace ReasLib.Analysis.Convex

/-- Build an explicit affine line in `ℝ²` with equation `x 1 = 1`
and record that the origin is not on it. -/
private lemma exists_affineLine_snd_eq_one :
    ∃ L : AffineSubspace ℝ (Fin 2 → ℝ),
      Module.finrank ℝ L.direction = 1 ∧
        ((L : Set (Fin 2 → ℝ)) = {x | x 1 = 1}) ∧
        ((0 : Fin 2 → ℝ) ∉ (L : Set (Fin 2 → ℝ))) := by
  let x0 : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let v : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let L : AffineSubspace ℝ (Fin 2 → ℝ) := AffineSubspace.mk' x0 (ℝ ∙ v)
  have hv_ne : v ≠ 0 := by
    intro hv
    have : (1 : ℝ) = 0 := by
      simpa [v] using congrArg (fun z : Fin 2 → ℝ => z 0) hv
    norm_num at this
  have hdir : L.direction = (ℝ ∙ v) := by
    simp [L]
  have hfinrank : Module.finrank ℝ L.direction = 1 := by
    rw [hdir]
    exact finrank_span_singleton hv_ne
  have hcarrier : (L : Set (Fin 2 → ℝ)) = {x : Fin 2 → ℝ | x 1 = 1} := by
    ext x
    constructor
    · intro hx
      have hxdir : x -ᵥ x0 ∈ (ℝ ∙ v) := by
        simpa [L] using (AffineSubspace.mem_mk'.1 hx)
      rcases (Submodule.mem_span_singleton).1 hxdir with ⟨a, ha⟩
      have ha1 : (a • v) 1 = (x -ᵥ x0) 1 := congrArg (fun z : Fin 2 → ℝ => z 1) ha
      have ha1' : x 1 - 1 = 0 := by
        simpa [v, x0, vsub_eq_sub] using ha1.symm
      have hx1 : x 1 = 1 := by linarith
      simpa using hx1
    · intro hx
      have hxdir : x -ᵥ x0 ∈ (ℝ ∙ v) := by
        refine (Submodule.mem_span_singleton).2 ?_
        refine ⟨x 0, ?_⟩
        ext i
        fin_cases i
        · simp [v, x0, vsub_eq_sub]
        · have hx1 : x 1 = 1 := hx
          simp [v, x0, vsub_eq_sub, hx1]
      have hxmk : x ∈ AffineSubspace.mk' x0 (ℝ ∙ v) := (AffineSubspace.mem_mk').2 hxdir
      have hxL : x ∈ L := by
        simpa [L] using hxmk
      exact hxL
  have h0not : (0 : Fin 2 → ℝ) ∉ (L : Set (Fin 2 → ℝ)) := by
    intro h0
    have hzero : (0 : Fin 2 → ℝ) 1 = 1 := by
      simp [hcarrier] at h0
    norm_num at hzero
  exact ⟨L, hfinrank, hcarrier, h0not⟩

/-- The explicit line `{x | x 1 = 1}` is polyhedral convex. -/
private lemma isPolyhedral_snd_eq_one :
    IsPolyhedralConvexSet 2 {x : Fin 2 → ℝ | x 1 = 1} := by
  let a : Fin 1 → Fin 2 → ℝ := fun _ => Pi.single 1 (1 : ℝ)
  let α : Fin 1 → ℝ := fun _ => 1
  let b : Fin 0 → Fin 2 → ℝ := fun _ => 0
  let β : Fin 0 → ℝ := fun _ => 0
  have hpoly :
      IsPolyhedralConvexSet 2
        {x : Fin 2 → ℝ | (∀ i, x ⬝ᵥ a i = α i) ∧ (∀ j, x ⬝ᵥ b j ≤ β j)} :=
    polyhedralConvexSet_solutionSet_linearEq_and_inequalities 2 1 0 a α b β
  have hEq :
      {x : Fin 2 → ℝ | (∀ i, x ⬝ᵥ a i = α i) ∧ (∀ j, x ⬝ᵥ b j ≤ β j)} =
        {x : Fin 2 → ℝ | x 1 = 1} := by
    ext x
    simp [a, α, b, β, dotProduct]
  rw [hEq] at hpoly
  exact hpoly

/-- The convex hull of the line `{x | x 1 = 1}` united with
`{0}` is not closed. -/
private lemma not_isClosed_convexHull_snd_eq_one_union_zero :
    ¬ IsClosed
      (convexHull ℝ
        ({x : Fin 2 → ℝ | x 1 = 1} ∪ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)))) := by
  rcases exists_affineLine_snd_eq_one with ⟨L, hLdim, hLset, h0notin⟩
  simpa only [hLset] using not_isClosed_convexHull_line_union_singleton hLdim h0notin

/-- The convex hull of the line `{x | x 1 = 1}` and the origin in `ℝ²` is not polyhedral. -/
private lemma not_isPolyhedral_convexHull_line_union_zero :
    ¬ IsPolyhedralConvexSet 2
      (convexHull ℝ
        ({x : Fin 2 → ℝ | x 1 = 1} ∪ ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)))) := by
  intro hpoly
  exact not_isClosed_convexHull_snd_eq_one_union_zero hpoly.closed_finite_faces.1

/-- The convex hull of the union of two polyhedral convex sets need not be
polyhedral; for instance, this occurs for a line and a point not on the line. -/
theorem exists_polyhedral_convexHull_union_not_polyhedral :
    ∃ (C₁ C₂ : Set (Fin 2 → ℝ)),
      IsPolyhedralConvexSet 2 C₁ ∧
        IsPolyhedralConvexSet 2 C₂ ∧
          ¬ IsPolyhedralConvexSet 2 (convexHull ℝ (C₁ ∪ C₂)) := by
  refine ⟨{x : Fin 2 → ℝ | x 1 = 1}, ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)), ?_, ?_, ?_⟩
  · exact isPolyhedral_snd_eq_one
  · exact isPolyhedralConvexSet_singleton_zero (m := 2)
  · exact not_isPolyhedral_convexHull_line_union_zero

end ReasLib.Analysis.Convex
