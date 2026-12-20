/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionOn
import Mathlib.Analysis.Convex.Slope

/-!
# Constancy of convex functions on affine subspaces

A convex real function on the whole real line is constant if it is bounded above.
Applying this fact to the affine line through each pair of points shows that an
extended-real convex function is constant on any affine subspace where it is finite
and has a uniform real upper bound.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 8.
-/

public section

/-- A convex real function bounded above on `ℝ` is antitone. -/
lemma convexOn_real_antitone_of_bddAbove {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hbounded : ∃ α, ∀ t, g t ≤ α) :
    Antitone g := by
  rcases hbounded with ⟨α, hα⟩
  intro s t hst
  by_cases hEq : s = t
  · subst hEq
    exact le_rfl
  · have hlt : s < t := lt_of_le_of_ne hst hEq
    by_contra hgt
    have hgt' : g s < g t := lt_of_not_ge hgt
    set m : ℝ := (g t - g s) / (t - s)
    have hmpos : 0 < m := by
      have hnum : 0 < g t - g s := sub_pos.mpr hgt'
      have hden : 0 < t - s := sub_pos.mpr hlt
      exact div_pos hnum hden
    set u : ℝ := t + (α - g t) / m + 1
    have htu : t < u := by
      have hnum : 0 ≤ α - g t := sub_nonneg.mpr (hα t)
      have hdiv : 0 ≤ (α - g t) / m := by
        exact div_nonneg hnum (le_of_lt hmpos)
      have hpos : 0 < (α - g t) / m + 1 := by linarith
      have hdiff : u - t = (α - g t) / m + 1 := by
        simp [u, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      have : 0 < u - t := by
        simpa [hdiff] using hpos
      exact (sub_pos).1 this
    have hmono :=
      ConvexOn.slope_mono_adjacent (f := g) hconv (by simp) (by simp) hlt htu
    have hbound : (g u - g t) / (u - t) ≤ (α - g t) / (u - t) := by
      have hgu : g u ≤ α := hα u
      have hgu' : g u - g t ≤ α - g t := sub_le_sub_right hgu (g t)
      have hden : 0 ≤ u - t := sub_nonneg.mpr (le_of_lt htu)
      exact div_le_div_of_nonneg_right hgu' hden
    have hle : m ≤ (α - g t) / (u - t) := by
      have hle' : (g t - g s) / (t - s) ≤ (α - g t) / (u - t) :=
        le_trans hmono hbound
      simpa [m] using hle'
    have hdiff : u - t = (α - g t) / m + 1 := by
      simp [u, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    have hden_pos : 0 < u - t := sub_pos.mpr htu
    have hmne : m ≠ 0 := by
      simpa [ne_comm] using (ne_of_gt hmpos)
    have hmul_div : m * ((α - g t) / m) = α - g t := by
      field_simp [hmne]
    have hmul : m * (u - t) = (α - g t) + m := by
      calc
        m * (u - t) = m * ((α - g t) / m + 1) := by
          simp [hdiff]
        _ = m * ((α - g t) / m) + m := by ring
        _ = (α - g t) + m := by
          simp [hmul_div]
    have hcalc : (α - g t) < m * (u - t) := by
      have hlt' : (α - g t) < (α - g t) + m := by linarith
      simpa [hmul] using hlt'
    have hbound_lt : (α - g t) / (u - t) < m :=
      (div_lt_iff₀ hden_pos).2 hcalc
    have hmcontra : m < m := lt_of_le_of_lt hle hbound_lt
    exact (lt_irrefl _ hmcontra)

/-- A convex real function bounded above on `ℝ` is constant. -/
lemma convexOn_real_const_of_bddAbove {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ g) (hbounded : ∃ α, ∀ t, g t ≤ α) :
    ∀ s t, g s = g t := by
  have hanti : Antitone g :=
    convexOn_real_antitone_of_bddAbove (g := g) hconv hbounded
  let negAff : ℝ →ᵃ[ℝ] ℝ := (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap
  have hconv_neg : ConvexOn ℝ Set.univ (fun x => g (-x)) := by
    simpa [negAff] using!
      (ConvexOn.comp_affineMap (f := g) (g := negAff) (s := (Set.univ : Set ℝ)) hconv)
  have hbounded_neg : ∃ α, ∀ t, g (-t) ≤ α := by
    rcases hbounded with ⟨α, hα⟩
    exact ⟨α, by intro t; simpa using hα (-t)⟩
  have hanti_neg : Antitone (fun x => g (-x)) :=
    convexOn_real_antitone_of_bddAbove (g := fun x => g (-x)) hconv_neg hbounded_neg
  have hmono : Monotone g := by
    intro s t hst
    have h := hanti_neg (a := -t) (b := -s) (by simpa using (neg_le_neg hst))
    simpa using h
  intro s t
  cases le_total s t with
  | inl hst =>
      exact le_antisymm (hmono hst) (hanti hst)
  | inr hts =>
      exact le_antisymm (hanti hts) (hmono hts)

/-- A bounded-above convex function is constant along any line in an affine set where it is
finite. -/
lemma line_const_of_bddAbove_on_affine {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) (M : AffineSubspace Real (Fin n → Real))
    (hfinite :
      ∀ x ∈ (M : Set (Fin n → Real)), f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal))
    (hbounded : ∃ α : Real, ∀ x ∈ (M : Set (Fin n → Real)), f x ≤ (α : EReal))
    {x0 x : Fin n → Real} (hx0 : x0 ∈ (M : Set (Fin n → Real)))
    (hx : x ∈ (M : Set (Fin n → Real))) :
    ∀ s t : ℝ, f (AffineMap.lineMap x0 x s) = f (AffineMap.lineMap x0 x t) := by
  let L : ℝ →ᵃ[ℝ] (Fin n → Real) := AffineMap.lineMap x0 x
  have hline_mem : ∀ t : ℝ, L t ∈ (M : Set (Fin n → Real)) := by
    intro t
    simpa [L] using (AffineMap.lineMap_mem (Q := M) t hx0 hx)
  have hconv_M : Convex ℝ (M : Set (Fin n → Real)) := M.convex
  have hconv_toReal :
      ConvexOn ℝ (M : Set (Fin n → Real)) (fun z => (f z).toReal) :=
    convexOn_toReal_on_affine_of_finite (hf := hf) (M := (M : Set _)) hconv_M hfinite
  have hpreim : L ⁻¹' (M : Set (Fin n → Real)) = Set.univ := by
    ext t
    constructor
    · intro _; simp
    · intro _
      exact hline_mem t
  have hconv_line : ConvexOn ℝ Set.univ (fun t => (f (L t)).toReal) := by
    have hconv' :=
      (ConvexOn.comp_affineMap (f := fun z => (f z).toReal) (g := L)
        (s := (M : Set (Fin n → Real))) hconv_toReal)
    simpa [hpreim, L] using! hconv'
  rcases hbounded with ⟨α, hα⟩
  have hbounded_line : ∀ t : ℝ, (f (L t)).toReal ≤ α := by
    intro t
    have htM : L t ∈ (M : Set (Fin n → Real)) := hline_mem t
    have hle : f (L t) ≤ (α : EReal) := hα _ htM
    have hbot : f (L t) ≠ (⊥ : EReal) := (hfinite _ htM).1
    have htop : (α : EReal) ≠ (⊤ : EReal) := EReal.coe_ne_top _
    have hle' := EReal.toReal_le_toReal hle hbot htop
    simpa using hle'
  have hconst :
      ∀ s t : ℝ, (f (L s)).toReal = (f (L t)).toReal :=
    convexOn_real_const_of_bddAbove (g := fun t => (f (L t)).toReal) hconv_line
      ⟨α, hbounded_line⟩
  intro s t
  have hEq : (f (L s)).toReal = (f (L t)).toReal := hconst s t
  have hsM : L s ∈ (M : Set (Fin n → Real)) := hline_mem s
  have htM : L t ∈ (M : Set (Fin n → Real)) := hline_mem t
  have hbot_s : f (L s) ≠ (⊥ : EReal) := (hfinite _ hsM).1
  have htop_s : f (L s) ≠ (⊤ : EReal) := (hfinite _ hsM).2
  have hbot_t : f (L t) ≠ (⊥ : EReal) := (hfinite _ htM).1
  have htop_t : f (L t) ≠ (⊤ : EReal) := (hfinite _ htM).2
  calc
    f (L s) = ((f (L s)).toReal : EReal) := (EReal.coe_toReal htop_s hbot_s).symm
    _ = ((f (L t)).toReal : EReal) := by simp [hEq]
    _ = f (L t) := EReal.coe_toReal htop_t hbot_t

/-- A convex extended-real-valued function is constant on an affine subspace where it is
finite and has a uniform real upper bound. -/
theorem convexFunction_const_on_affine_of_finite_boundedAbove {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunction f)
    (M : AffineSubspace Real (Fin n → Real))
    (hfinite :
      ∀ x ∈ (M : Set (Fin n → Real)), f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal))
    (hbounded : ∃ α : Real, ∀ x ∈ (M : Set (Fin n → Real)), f x ≤ (α : EReal)) :
    ∃ c : EReal, ∀ x ∈ (M : Set (Fin n → Real)), f x = c := by
  classical
  by_cases hMempty : (M : Set (Fin n → Real)) = ∅
  · refine ⟨0, ?_⟩
    intro x hx
    simp [hMempty] at hx
  · have hMne : (M : Set (Fin n → Real)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hMempty
    rcases hMne with ⟨x0, hx0⟩
    refine ⟨f x0, ?_⟩
    intro x hx
    have hline :=
      line_const_of_bddAbove_on_affine (f := f) (hf := hf) (M := M) hfinite hbounded hx0 hx
    have hEq := hline 1 0
    simpa using hEq
