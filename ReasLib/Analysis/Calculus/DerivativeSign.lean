/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Derivative signs and monotonicity

On an order-connected subset of the reals, a differentiable function is
constant if its ordinary derivative vanishes. For such a set with nonempty
interior, nonnegative and nonpositive derivatives characterize monotone
and antitone functions, respectively. A negative derivative at zero also
implies that all sufficiently small positive arguments give values strictly
below the value at zero.
-/

open Set Filter
open scoped Topology

/-- A differentiable real function whose ordinary derivative vanishes on an
order-connected set takes equal values at every two points of that set. -/
public lemma Set.OrdConnected.eq_of_deriv_eq_zero {I : Set ℝ} (hI : Set.OrdConnected I) {f : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ f I) (hderiv : ∀ x ∈ I, deriv f x = 0) :
    ∀ {x y}, x ∈ I → y ∈ I → f x = f y := by
  have hconst :
      ∀ {x y}, x < y → x ∈ I → y ∈ I → f y = f x := by
    intro x y hxy hx hy
    have hsubset : Set.Icc x y ⊆ I := hI.out hx hy
    have hcont : ContinuousOn f (Set.Icc x y) :=
      (hdiff.continuousOn).mono hsubset
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo x y) :=
      hdiff.mono (by
        intro z hz
        exact hsubset (Set.Ioo_subset_Icc_self hz))
    rcases exists_deriv_eq_slope f hxy hcont hdiff' with ⟨c, hc, hsec⟩
    have hcI : c ∈ I := hsubset (Set.Ioo_subset_Icc_self hc)
    have hdc : deriv f c = 0 := hderiv c hcI
    have hzero : f y - f x = 0 := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      have hprod := (eq_div_iff hne).mp hsec
      simpa [hdc] using hprod.symm
    exact sub_eq_zero.mp hzero
  intro x y hx hy
  rcases lt_trichotomy x y with hlt | hEq | hgt
  · exact (hconst hlt hx hy).symm
  · subst hEq; rfl
  · exact hconst hgt hy hx

/-- On a nondegenerate order-connected set, a differentiable real function is monotone
if and only if its ordinary derivative is nonnegative everywhere on that set. -/
public lemma Set.OrdConnected.monotoneOn_iff_deriv_nonneg {I : Set ℝ} (hI : Set.OrdConnected I)
    (hInt : (interior I).Nonempty) {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I) :
    (MonotoneOn f I ↔ ∀ x ∈ I, 0 ≤ deriv f x) := by
  constructor
  · intro hmono x hx
    have hnonnegWithin : 0 ≤ derivWithin f I x :=
      (hmono.derivWithin_nonneg (x := x))
    by_cases hAt : DifferentiableAt ℝ f x
    · have hUD : UniqueDiffWithinAt ℝ I x :=
        uniqueDiffWithinAt_convex hI.convex hInt (subset_closure hx)
      have hderiv :
          derivWithin f I x = deriv f x := hAt.derivWithin hUD
      simpa [hderiv] using hnonnegWithin
    · have hzero : deriv f x = 0 := deriv_zero_of_not_differentiableAt hAt
      have hzero' : 0 ≤ deriv f x := by simp [hzero]
      exact hzero'
  · intro hderiv
    have hderiv_int : ∀ x ∈ interior I, 0 ≤ deriv f x := fun x hx =>
      hderiv x (interior_subset hx)
    have hcont : ContinuousOn f I := hdiff.continuousOn
    have hdiff_int : DifferentiableOn ℝ f (interior I) :=
      hdiff.mono interior_subset
    exact
      monotoneOn_of_deriv_nonneg hI.convex hcont hdiff_int hderiv_int

/-- On a nondegenerate order-connected set, a differentiable real function is antitone
if and only if its ordinary derivative is nonpositive everywhere on that set. -/
public lemma Set.OrdConnected.antitoneOn_iff_deriv_nonpos {I : Set ℝ} (hI : Set.OrdConnected I)
    (hInt : (interior I).Nonempty) {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I) :
    (AntitoneOn f I ↔ ∀ x ∈ I, deriv f x ≤ 0) := by
  constructor
  · intro hant x hx
    have hnonposWithin : derivWithin f I x ≤ 0 :=
      (hant.derivWithin_nonpos (x := x))
    by_cases hAt : DifferentiableAt ℝ f x
    · have hUD : UniqueDiffWithinAt ℝ I x :=
        uniqueDiffWithinAt_convex hI.convex hInt (subset_closure hx)
      have hderiv : derivWithin f I x = deriv f x := hAt.derivWithin hUD
      simpa [hderiv] using hnonposWithin
    · have hzero : deriv f x = 0 := deriv_zero_of_not_differentiableAt hAt
      have hzero' : deriv f x ≤ 0 := by simp [hzero]
      exact hzero'
  · intro hderiv
    have hderiv_int : ∀ x ∈ interior I, deriv f x ≤ 0 := fun x hx =>
      hderiv x (interior_subset hx)
    have hcont : ContinuousOn f I := hdiff.continuousOn
    have hdiff_int : DifferentiableOn ℝ f (interior I) :=
      hdiff.mono interior_subset
    exact antitoneOn_of_deriv_nonpos hI.convex hcont hdiff_int hderiv_int


open SignType

/-- If the derivative of `φ` at `0` is negative, then `φ τ < φ 0` for every
sufficiently small positive `τ`. -/
public lemma HasDerivAt.exists_right_lt_of_neg {φ : ℝ → ℝ} {φ' : ℝ}
    (hφ : HasDerivAt φ φ' 0) (hneg : φ' < 0) :
    ∃ δ > 0, ∀ ⦃τ : ℝ⦄, 0 < τ → τ < δ → φ τ < φ 0 := by
  -- Normalize to a function vanishing at `0`, so the derivative-sign theorem applies directly.
  let ψ : ℝ → ℝ := fun τ ↦ φ τ - φ 0
  have hψ : HasDerivAt ψ φ' 0 := by
    simpa [ψ] using hφ.sub_const (φ 0)
  have hsign : ∀ᶠ x in 𝓝 0, sign (ψ x) = sign (0 - x) := by
    exact eventually_nhdsWithin_sign_eq_of_deriv_neg
      (f := ψ) (by rwa [hψ.deriv]) (by simp [ψ])
  -- Extract an explicit interval around `0` from the neighborhood statement.
  rcases mem_nhds_iff_exists_Ioo_subset.mp hsign with ⟨l, u, hzero, hIoo⟩
  let δ : ℝ := min (-l) u
  have hδ : 0 < δ := by
    refine lt_min ?_ hzero.2
    linarith [hzero.1]
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ hτδ
  have hmem : τ ∈ Set.Ioo l u := by
    refine ⟨lt_trans hzero.1 hτ, lt_of_lt_of_le hτδ (min_le_right _ _)⟩
  have hsignτ : sign (ψ τ) = sign (0 - τ) := hIoo hmem
  have hψneg : ψ τ < 0 := by
    apply (sign_eq_neg_one_iff).mp
    rw [hsignτ]
    exact sign_neg (by linarith)
  exact sub_neg.mp hψneg

/-- A real function that vanishes at zero and has negative derivative there is strictly
negative on some interval `(0, δ)` with `δ > 0`. -/
public lemma exists_posInterval_lt_zero_of_hasDerivAt_neg_zero {g : ℝ → ℝ} {g' : ℝ}
    (hg : HasDerivAt g g' 0) (hg' : g' < 0) (h0 : g 0 = 0) :
    ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ → g α < 0 := by
  obtain ⟨δ, hδ, hlt⟩ := hg.exists_right_lt_of_neg hg'
  refine ⟨δ, hδ, ?_⟩
  intro α hα hαδ
  simpa only [h0] using hlt hα hαδ

/-- A strict derivative test with the derivative supplied explicitly.
It suffices to check its sign in the open interval. -/
public theorem Real.pos_of_pos_deriv {f g : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hf : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc 0 u, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Ioo 0 u, 0 < g x) : 0 < f u := by
  obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f g hu
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
  rw [hf, sub_zero, sub_zero] at e
  exact (div_pos_iff_of_pos_right hu).mp (e ▸ hg x hx)
