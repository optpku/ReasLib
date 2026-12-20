/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.AffineSpace.Basic
public import ReasLib.Analysis.Convex.RecessionCone.Lineality
import ReasLib.Analysis.Convex.RecessionCone.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Rank and affine lines in convex sets

A nonempty convex Euclidean set has rank zero exactly when its coordinate
image is affine. For a closed convex set, rank equals affine dimension
exactly when the coordinate image contains no affine line. The latter
criterion identifies the presence of a line with a nonzero lineality
direction in the nonempty case.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open scoped Pointwise

/-- A nonempty convex set has rank zero if and only if its coordinate image is affine. -/
theorem rank_eq_zero_iff_isAffineSet {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex Real C) :
    Set.rank C = 0 ↔
      IsAffineSet n
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n) :
            EuclideanSpace Real (Fin n) → Fin n → Real)
          '' C) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  constructor
  · intro hrank
    obtain ⟨x0, hx0, hCeq⟩ :=
      C_eq_translate_linealitySpace (C := C) hCne hCconv hrank
    rcases linealitySpace_isSubmodule (C := C) hCconv with ⟨L, hL⟩
    let s : AffineSubspace Real (EuclideanSpace Real (Fin n)) := AffineSubspace.mk' x0 L
    have hCeq' : C = (fun v => x0 + v) '' (L : Set (EuclideanSpace Real (Fin n))) := by
      simpa [hL] using hCeq
    have hs : (s : Set (EuclideanSpace Real (Fin n))) = C := by
      have hmk :
          (s : Set (EuclideanSpace Real (Fin n))) =
            (fun v => x0 + v) '' (L : Set (EuclideanSpace Real (Fin n))) := by
        ext x
        constructor
        · intro hx
          refine ⟨x - x0, ?_, ?_⟩
          · simpa [vsub_eq_sub] using! hx
          · simp
        · rintro ⟨v, hv, rfl⟩
          have : (x0 + v) -ᵥ x0 = v := by
            simp
          simpa [s, AffineSubspace.mem_mk', this] using hv
      calc
        (s : Set (EuclideanSpace Real (Fin n))) =
            (fun v => x0 + v) '' (L : Set (EuclideanSpace Real (Fin n))) := hmk
        _ = C := hCeq'.symm
    have hAff :
        ∃ s' : AffineSubspace Real (Fin n → Real),
          (s' : Set (Fin n → Real)) = e '' C := by
      refine ⟨s.map (e.toLinearEquiv.toLinearMap.toAffineMap), ?_⟩
      simp [AffineSubspace.coe_map, hs]
    exact (isAffineSet_iff_affineSubspace n (e '' C)).2 hAff
  · intro hAff
    rcases (isAffineSet_iff_affineSubspace n (e '' C)).1 hAff with ⟨s, hs⟩
    let s' : AffineSubspace Real (EuclideanSpace Real (Fin n)) :=
      AffineSubspace.map (e.symm.toLinearEquiv.toLinearMap.toAffineMap) s
    have hs' : (s' : Set (EuclideanSpace Real (Fin n))) = C := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y, hy, rfl⟩
        have hy' : y ∈ e '' C := by
          simpa [hs] using hy
        rcases hy' with ⟨z, hz, rfl⟩
        simpa using hz
      · intro hx
        refine ⟨e x, ?_, ?_⟩
        · have : e x ∈ e '' C := ⟨x, hx, rfl⟩
          simpa [hs] using this
        · simp
    have hne : (s' : Set (EuclideanSpace Real (Fin n))).Nonempty := by
      simpa [hs'] using hCne
    have hrank : Set.rank (s' : Set (EuclideanSpace Real (Fin n))) = 0 :=
      rank_affineSubspace_eq_zero (M := s') hne
    simpa [hs'] using hrank

/-- A nonzero lineality direction of a nonempty set gives an affine line in its coordinate image. -/
lemma exists_line_of_nonzero_lineality {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hlin : ∃ y, y ≠ 0 ∧ y ∈ Set.linealitySpace C) :
    ∃ L : Set (Fin n → Real), IsLine n L ∧
      L ⊆
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n) :
            EuclideanSpace Real (Fin n) → Fin n → Real)
          '' C) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  rcases hCne with ⟨x0, hx0⟩
  rcases hlin with ⟨y, hyne, hy⟩
  have hyne' : e y ≠ 0 := by
    intro h
    apply hyne
    have h' := congrArg e.symm h
    simpa using h'
  let L : Set (Fin n → Real) :=
    SetTranslate n (Submodule.span Real {e y} : Set (Fin n → Real)) (e x0)
  have hLline : IsLine n L := by
    simpa [L] using
      (isLine_of_translate_span_singleton (n := n) (y := e y) hyne' (x0 := e x0))
  have hsubset : L ⊆ e '' C := by
    intro z hz
    rcases hz with ⟨v, hv, rfl⟩
    have hv' : v ∈ (Real ∙ e y) := hv
    rcases (Submodule.mem_span_singleton).1 hv' with ⟨r, rfl⟩
    rw [Set.linealitySpace_eq_coe_linealitySubmodule, SetLike.mem_coe,
      mem_linealitySubmodule_iff, mem_linealitySpace_iff] at hy
    have hx : x0 + r • y ∈ C := hy hx0 r
    refine ⟨x0 + r • y, hx, ?_⟩
    calc
      e (x0 + r • y) = e x0 + r • e y := by simp
      _ = r • e y + e x0 := by simp [add_comm]
  exact ⟨L, hLline, hsubset⟩

/-- An affine line in the coordinate image of a nonempty closed convex set gives a nonzero lineality direction. -/
lemma nonzero_lineality_of_line {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex Real C)
    (hline :
      ∃ L : Set (Fin n → Real), IsLine n L ∧
        L ⊆
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n) :
              EuclideanSpace Real (Fin n) → Fin n → Real)
            '' C)) :
    ∃ y : EuclideanSpace Real (Fin n), y ≠ 0 ∧ y ∈ Set.linealitySpace C := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  rcases hline with ⟨L, hLline, hLsubset⟩
  obtain ⟨a, y₀, hy₀, rfl⟩ := isLine_iff_exists_translate_span_singleton.mp hLline
  let S := Submodule.span ℝ {y₀}
  have ha : a ∈ SetTranslate n (S : Set (Fin n → ℝ)) a := ⟨0, S.zero_mem, zero_add a⟩
  obtain ⟨a₀, ha₀, hea₀⟩ := hLsubset ha
  change e a₀ = a at hea₀
  let y : EuclideanSpace ℝ (Fin n) := e.symm y₀
  have hy : y ≠ 0 := by
    intro h
    apply hy₀
    simpa [y] using congrArg e h
  have hhalf (d : Fin n → ℝ) (hd : d ∈ S) (t : ℝ) : a₀ + t • e.symm d ∈ C := by
    have hz : a + t • d ∈ SetTranslate n (S : Set (Fin n → ℝ)) a :=
      ⟨t • d, S.smul_mem t hd, add_comm _ _⟩
    obtain ⟨z, hzC, hez⟩ := hLsubset hz
    change e z = a + t • d at hez
    have heq : z = a₀ + t • e.symm d := by
      apply e.injective
      simpa [hea₀] using hez
    exact heq ▸ hzC
  have hy₀S : y₀ ∈ S := Submodule.subset_span (Set.mem_singleton y₀)
  have hpos : y ∈ Set.rayRecessionCone ℝ C :=
    halfline_mem_recessionCone hCne hCclosed hCconv fun t _ => hhalf y₀ hy₀S t
  have hneg : -y ∈ Set.rayRecessionCone ℝ C :=
    halfline_mem_recessionCone hCne hCclosed hCconv fun t _ => by
      simpa [y] using hhalf (-y₀) (S.neg_mem hy₀S) t
  exact ⟨y, hy, ⟨by simpa using hneg, hpos⟩⟩

/-- The rank of a closed convex set equals its affine dimension if and only if its coordinate
image contains no affine line. -/
theorem rank_eq_dim_iff_no_lines {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCclosed : IsClosed C) (hCconv : Convex Real C) :
    Set.rank C = Module.finrank Real (affineSpan Real C).direction ↔
      ¬ ∃ L : Set (Fin n → Real), IsLine n L ∧
        L ⊆
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n) :
              EuclideanSpace Real (Fin n) → Fin n → Real)
            '' C) := by
  classical
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  by_cases hCne : C.Nonempty
  · have hrank :
        Set.rank C = Module.finrank Real (affineSpan Real C).direction ↔
          Module.finrank Real (Submodule.span Real (Set.linealitySpace C)) = 0 :=
      rank_eq_dim_iff_lineality_finrank_zero (C := C) hCne hCconv
    have hline_iff :
        (∃ y, y ≠ 0 ∧ y ∈ Set.linealitySpace C) ↔
          ∃ L : Set (Fin n → Real), IsLine n L ∧ L ⊆ e '' C := by
      constructor
      · intro hy
        exact exists_line_of_nonzero_lineality (C := C) hCne hy
      · intro hline
        exact nonzero_lineality_of_line (C := C) hCne hCclosed hCconv hline
    have hno_line_iff :
        (¬ ∃ y, y ≠ 0 ∧ y ∈ Set.linealitySpace C) ↔
          ¬ ∃ L : Set (Fin n → Real), IsLine n L ∧ L ⊆ e '' C :=
      not_congr hline_iff
    have hfin_no :
        Module.finrank Real (Submodule.span Real (Set.linealitySpace C)) = 0 ↔
          ¬ ∃ y, y ≠ 0 ∧ y ∈ Set.linealitySpace C := by
      constructor
      · intro hfin
        have hspan_eq :
            Submodule.span Real (Set.linealitySpace C) = ⊥ :=
          (Submodule.finrank_eq_zero (S := Submodule.span Real (Set.linealitySpace C))).1 hfin
        intro hy
        rcases hy with ⟨y, hyne, hy⟩
        have hyspan :
            y ∈ Submodule.span Real (Set.linealitySpace C) :=
          Submodule.subset_span hy
        have hy0 : y = 0 := by
          have : y ∈ (⊥ : Submodule Real (EuclideanSpace Real (Fin n))) := by
            simpa [hspan_eq] using hyspan
          simpa using this
        exact hyne hy0
      · intro hno
        have hsubset :
            Set.linealitySpace C ⊆ ({0} : Set (EuclideanSpace Real (Fin n))) := by
          intro y hy
          by_contra hyne
          have hyne' : y ≠ 0 := by
            simpa using hyne
          exact hno ⟨y, hyne', hy⟩
        have hspan_eq :
            Submodule.span Real (Set.linealitySpace C) = ⊥ :=
          (Submodule.span_eq_bot).2 hsubset
        exact
          (Submodule.finrank_eq_zero (S := Submodule.span Real (Set.linealitySpace C))).2 hspan_eq
    exact hrank.trans (hfin_no.trans hno_line_iff)
  · have hCempty : C = ∅ := by
      classical
      by_contra hne
      exact hCne (Set.nonempty_iff_ne_empty.2 hne)
    have hleft :
        Set.rank C = Module.finrank Real (affineSpan Real C).direction := by
      have hspan : affineSpan Real C = ⊥ := (affineSpan_eq_bot (k := Real) (s := C)).2 hCempty
      have hdir : (affineSpan Real C).direction = ⊥ := by
        simp [hspan]
      have hdir0 : Module.finrank Real (affineSpan Real C).direction = 0 := by
        simp [hdir]
      have hrank0 : Set.rank C = 0 := by
        simp [Set.rank, hdir0]
      simp [hdir0, hrank0]
    have hright :
        ¬ ∃ L : Set (Fin n → Real), IsLine n L ∧ L ⊆ e '' C := by
      intro hline
      rcases hline with ⟨L, hLline, hLsubset⟩
      have hneL : Set.Nonempty L := nonempty_of_isLine hLline
      rcases hneL with ⟨x, hx⟩
      have hx' : x ∈ e '' C := hLsubset hx
      rcases hx' with ⟨y, hy, _⟩
      exact hCne ⟨y, hy⟩
    constructor
    · intro _; exact hright
    · intro _; exact hleft
