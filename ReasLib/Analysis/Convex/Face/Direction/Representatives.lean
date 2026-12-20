/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Face.Direction
import Mathlib.Tactic

/-!
# Representatives of extreme directions

Any two direction vectors of the same half-line differ by a positive scalar.
Consequently, a set with finitely many faces has a finite set of extreme directions
such that every extreme direction is a positive multiple of one of them. The
representatives are obtained by choosing a direction from each half-line face.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise Topology

/-- Directions of the same half-line are positive multiples. -/
lemma IsDirectionOf.exists_pos_smul
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C' : Set E} {d d0 : E}
    (hd : IsDirectionOf (𝕜 := ℝ) C' d) (hd0 : IsDirectionOf (𝕜 := ℝ) C' d0) :
    ∃ t : ℝ, 0 < t ∧ d = t • d0 := by
  classical
  rcases hd with ⟨x, hdne, hC⟩
  rcases hd0 with ⟨x0, hd0ne, hC0⟩
  have hxmem : x ∈ C' := by
    have hxmem' :
        x + (0 : ℝ) • d ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
      refine ⟨0, ?_, ?_⟩
      · simp
      · simp
    simpa [hC] using hxmem'
  have hx0mem : x0 ∈ C' := by
    have hx0mem' :
        x0 + (0 : ℝ) • d0 ∈ (fun t : ℝ => x0 + t • d0) '' Set.Ici (0 : ℝ) := by
      refine ⟨0, ?_, ?_⟩
      · simp
      · simp
    simpa [hC0] using hx0mem'
  have hx0repr : ∃ s : ℝ, 0 ≤ s ∧ x0 = x + s • d := by
    have : x0 ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
      simpa [hC] using hx0mem
    rcases this with ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  have hx0d0repr : ∃ u : ℝ, 0 ≤ u ∧ x0 + d0 = x + u • d := by
    have hx0d0mem : x0 + d0 ∈ C' := by
      have hx0d0mem' :
          x0 + (1 : ℝ) • d0 ∈ (fun t : ℝ => x0 + t • d0) '' Set.Ici (0 : ℝ) := by
        refine ⟨1, ?_, ?_⟩
        · norm_num
        · simp
      simpa [hC0] using hx0d0mem'
    have : x0 + d0 ∈ (fun t : ℝ => x + t • d) '' Set.Ici (0 : ℝ) := by
      simpa [hC] using hx0d0mem
    rcases this with ⟨u, hu, hEq⟩
    exact ⟨u, hu, hEq.symm⟩
  rcases hx0repr with ⟨s, hs, hx0eq⟩
  rcases hx0d0repr with ⟨u, hu, hx0d0eq⟩
  have hparam_unique : ∀ {t t' : ℝ}, x + t • d = x + t' • d → t = t' := by
    intro t t' hEq
    have hEq' : t • d = t' • d := by
      exact add_left_cancel hEq
    have hzero : (t - t') • d = 0 := by
      calc
        (t - t') • d = t • d - t' • d := by
          simpa using (sub_smul t t' d)
        _ = 0 := by simpa [hEq']
    rcases smul_eq_zero.mp hzero with ht | hdzero
    · exact sub_eq_zero.mp ht
    · exact (hdne hdzero).elim
  have hparam_nonneg : ∀ t : ℝ, x + t • d ∈ C' → 0 ≤ t := by
    intro t ht
    have ht' : x + t • d ∈ (fun u : ℝ => x + u • d) '' Set.Ici (0 : ℝ) := by
      simpa [hC] using ht
    rcases ht' with ⟨u, hu, hEq⟩
    have htu : t = u := hparam_unique hEq.symm
    simpa [htu] using hu
  have hd0eq : d0 = (u - s) • d := by
    have h1 := congrArg (fun y => y - x0) hx0d0eq
    have h1' : d0 = x + u • d - x0 := by
      simpa using h1
    calc
      d0 = x + u • d - x0 := h1'
      _ = x + u • d - (x + s • d) := by simp [hx0eq]
      _ = u • d - s • d := by
        simpa [add_assoc] using (add_sub_add_left_eq_sub (u • d) (s • d) x)
      _ = (u - s) • d := by
        symm
        simpa using (sub_smul u s d)
  let r : ℝ := u - s
  have hrne : r ≠ 0 := by
    intro hrzero
    have : d0 = 0 := by
      simpa [r, hrzero] using hd0eq
    exact hd0ne this
  have hrpos : 0 < r := by
    by_contra hnotpos
    have hrle : r ≤ 0 := by linarith
    have hrlt : r < 0 := lt_of_le_of_ne hrle hrne
    let t : ℝ := (s + 1) / (-r)
    have htpos : 0 ≤ t := by
      have hnum : 0 ≤ s + 1 := by linarith
      have hden : 0 < -r := by linarith
      exact div_nonneg hnum (le_of_lt hden)
    have hx0t_mem : x0 + t • d0 ∈ C' := by
      have : x0 + t • d0 ∈ (fun q : ℝ => x0 + q • d0) '' Set.Ici (0 : ℝ) := by
        refine ⟨t, ?_, rfl⟩
        simpa [t] using htpos
      simpa [hC0] using this
    have hx0t_eq : x0 + t • d0 = x + (s + t * r) • d := by
      calc
        x0 + t • d0 = (x + s • d) + t • (r • d) := by
          simp [hx0eq, hd0eq, r, add_assoc]
        _ = x + (s • d + t • (r • d)) := by
          simp [add_assoc]
        _ = x + (s • d + (t * r) • d) := by
          simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
        _ = x + (s + t * r) • d := by
          have hsum : s • d + (t * r) • d = (s + t * r) • d := by
            symm
            simpa using (add_smul s (t * r) d)
          simp [hsum]
    have hx0t_mem' : x + (s + t * r) • d ∈ C' := by
      simpa [hx0t_eq] using hx0t_mem
    have hnonneg : 0 ≤ s + t * r := hparam_nonneg (s + t * r) hx0t_mem'
    have hcalc : s + t * r = -1 := by
      dsimp [t]
      field_simp [hrne]
      ring
    have : (0 : ℝ) ≤ -1 := by
      simpa [hcalc] using hnonneg
    linarith
  have hd0eq' : d0 = r • d := by
    simpa [r] using hd0eq
  have hd_eq : d = (1 / r) • d0 := by
    have hmul := congrArg (fun v => (1 / r) • v) hd0eq'
    have hmul' : (1 / r) • d0 = d := by
      calc
        (1 / r) • d0 = (1 / r) • (r • d) := by simpa [hd0eq']
        _ = (1 / r * r) • d := by simp [smul_smul]
        _ = d := by
          have hcoef : (r⁻¹ * r : ℝ) = 1 := by
            field_simp [hrne]
          simpa [hcoef]
    exact hmul'.symm
  refine ⟨1 / r, ?_, hd_eq⟩
  exact one_div_pos.mpr hrpos

/-- Finite faces give finitely many direction representatives. -/
lemma exists_finite_extremeDirection_representatives
    {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} :
    {F : Set E | IsFace (𝕜 := ℝ) C F}.Finite →
      ∃ S₁ : Set E,
        Set.Finite S₁ ∧
          (∀ d, IsExtremeDirection (𝕜 := ℝ) C d →
            ∃ d0 ∈ S₁, ∃ t : ℝ, 0 < t ∧ d = t • d0) ∧
          S₁ ⊆ {d : E | IsExtremeDirection (𝕜 := ℝ) C d} := by
  classical
  intro hfaces
  let H : Set (Set E) := {C' : Set E | IsHalfLineFace (𝕜 := ℝ) C C'}
  have hHsubset : H ⊆ {F : Set E | IsFace (𝕜 := ℝ) C F} := by
    intro C' hC'
    exact hC'.1
  have hHfinite : H.Finite := hfaces.subset hHsubset
  have hdir :
      ∀ C' : {C' : Set E // C' ∈ H},
        ∃ d : E, IsDirectionOf (𝕜 := ℝ) (C' : Set E) d := by
    intro C'
    rcases C'.2 with ⟨_hface, ⟨d, hdir⟩⟩
    exact ⟨d, hdir⟩
  choose g hg using hdir
  let S₁ : Set E := Set.range g
  have hS₁finite : Set.Finite S₁ := by
    classical
    have : Finite {C' : Set E // C' ∈ H} := by
      simpa using (Set.finite_coe_iff.mpr hHfinite)
    simpa [S₁] using (Set.finite_range g)
  refine ⟨S₁, hS₁finite, ?_, ?_⟩
  · intro d hdext
    rcases hdext with ⟨C', hhalf, hdir'⟩
    have hC'H : (C' : Set E) ∈ H := hhalf
    let C'sub : {C' : Set E // C' ∈ H} := ⟨C', hC'H⟩
    have hd0dir : IsDirectionOf (𝕜 := ℝ) (C' : Set E) (g C'sub) := hg C'sub
    rcases
        IsDirectionOf.exists_pos_smul
          (C' := C') (d := d) (d0 := g C'sub) hdir' hd0dir with
      ⟨t, ht, hdeq⟩
    refine ⟨g C'sub, ?_, t, ht, hdeq⟩
    exact ⟨C'sub, rfl⟩
  · intro d hd
    rcases hd with ⟨C'sub, rfl⟩
    have hhalf : IsHalfLineFace (𝕜 := ℝ) C (C'sub : Set E) := C'sub.2
    exact ⟨C'sub, hhalf, hg C'sub⟩
