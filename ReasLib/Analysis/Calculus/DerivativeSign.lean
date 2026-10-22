module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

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

