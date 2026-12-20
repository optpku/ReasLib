/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability.FiniteRemainder
public import ReasLib.Analysis.Calculus.Gradient.Coordinate
public import ReasLib.Analysis.Convex.FunctionOn

/-!
# Coordinate differentiability of extended-real functions

A coordinate gradient on `Fin n → ℝ` is specified by the vanishing of a first-order error
quotient along a restricted punctured neighborhood. Coordinate differentiability also requires
the function to be finite near the base point.

This condition is equivalent to Fréchet differentiability of the real representative at a
point in the interior of the finite domain. The module identifies the chosen coordinate
gradient with the Euclidean gradient of that representative.
-/

open scoped Topology

@[expose] public section

namespace ERealFunction

/-- The first-order error quotient for an `EReal`-valued function along finite-valued points. -/
noncomputable def coordinateGradientErrorQuotient {n : Nat} (f : (Fin n → Real) → EReal)
    (x g : Fin n → Real) : (Fin n → Real) → Real :=
  fun z => (((f z - f x).toReal) - g ⬝ᵥ (z - x)) / ‖z - x‖

/-- An `EReal`-valued function has gradient `g` at `x` when `f x` is finite and the normalized
first-order error tends to `0` as `z → x` through finite-valued points of the punctured
neighborhood of `x`. -/
noncomputable def HasCoordinateGradientAt {n : Nat} (f : (Fin n → Real) → EReal)
    (x g : Fin n → Real) : Prop :=
  f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
    Filter.Tendsto (coordinateGradientErrorQuotient f x g)
      (nhdsWithin x
        ({z | z ≠ x} ∩ _root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f))
      (nhds 0)

/-- An `EReal`-valued function on `ℝ^n` is differentiable at `x` when there
exists a vector `g` such that `f x` is finite and
`(f z - f x - g ⬝ᵥ (z - x)) / ‖z - x‖ → 0` as `z → x` through punctured nearby points where `f`
is finite. In addition, nearby punctured points are eventually finite-valued, so the first-order
expansion can be evaluated along every sufficiently short ray. -/
noncomputable def CoordinateDifferentiableAt {n : Nat} (f : (Fin n → Real) → EReal)
    (x : Fin n → Real) : Prop :=
  ∃ g : Fin n → Real,
    HasCoordinateGradientAt f x g ∧
      (∀ᶠ z in nhdsWithin x ({z | z ≠ x}),
        z ∈ _root_.effectiveDomain (Set.univ : Set (Fin n → Real)) f ∧ f z ≠ ⊥)

/-- The coordinate gradient-error definition agrees with Fréchet differentiability
of the real representative on the interior of the finite domain. -/
theorem coordinateDifferentiableAt_iff_is_differentiable_at
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} :
    CoordinateDifferentiableAt f x ↔ is_differentiable_at f x := by
  have hq (g : Fin n → ℝ) : coordinateGradientErrorQuotient f x g =
      fun y => ((f y - f x).toReal - g ⬝ᵥ (y - x)) / ‖y - x‖ := rfl
  have hdomain (z : Fin n → ℝ) : z ∈ _root_.effectiveDomain Set.univ f ∧ f z ≠ ⊥ ↔
      z ∈ finite_domain f := by
    rw [effectiveDomain_univ_eq_effective_domain, mem_finite_domain]
  have hfilter (hne : ∀ᶠ z in 𝓝[≠] x, z ∈ finite_domain f) :
      nhdsWithin x ({z | z ≠ x} ∩ _root_.effectiveDomain Set.univ f) = 𝓝[≠] x :=
    nhdsWithin_inter_of_mem' (hne.mono fun z hz => ((hdomain z).mpr hz).1)
  constructor
  · rintro ⟨g, ⟨ht, hb, hlim⟩, hnear⟩
    have hne : ∀ᶠ z in 𝓝[≠] x, z ∈ finite_domain f :=
      hnear.mono fun z hz => (hdomain z).mp hz
    have hx : x ∈ interior (finite_domain f) := by
      rw [mem_interior_iff_mem_nhds, ← nhdsNE_sup_pure x, Filter.mem_sup]
      exact ⟨hne, (mem_finite_domain_iff).mpr ⟨ht, hb⟩⟩
    refine ⟨hx, ⟨dotProductStrongDual g, ?_⟩⟩
    apply (hasFDerivAt_toReal_iff_tendsto_ereal_remainder hx _).mpr
    simpa only [hq g, dotProductStrongDual_apply, hfilter hne] using hlim
  · rintro ⟨hx, L, hL⟩
    obtain ⟨g, hg⟩ := strongDual_eq_dotProduct_fin L
    have hne : ∀ᶠ z in 𝓝[≠] x, z ∈ finite_domain f :=
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx)
    have hfin := mem_finite_domain_iff.mp (interior_subset hx)
    refine ⟨g, ⟨hfin.1, hfin.2, ?_⟩, hne.mono fun z hz => (hdomain z).mpr hz⟩
    simpa only [hq g, hfilter hne, hg] using
      (hasFDerivAt_toReal_iff_tendsto_ereal_remainder hx L).mp hL

/-- A chosen gradient witness for an `EReal`-differentiable function at `x`. -/
noncomputable def coordinateGradientAt {n : Nat} {f : (Fin n → Real) → EReal}
    {x : Fin n → Real} (hf : CoordinateDifferentiableAt f x) : Fin n → Real :=
  Classical.choose hf

/-- The chosen differentiability witness satisfies the first-order expansion predicate. -/
theorem CoordinateDifferentiableAt.hasCoordinateGradientAt {n : Nat} {f : (Fin n → Real) → EReal}
    {x : Fin n → Real} (hf : CoordinateDifferentiableAt f x) :
    HasCoordinateGradientAt f x (coordinateGradientAt hf) :=
  (Classical.choose_spec hf).1

/-- A coordinate gradient witness yields the Fréchet derivative of the real representative
when nearby punctured points have finite values. -/
theorem HasCoordinateGradientAt.hasFDerivAt {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {x g : Fin n → ℝ} (hg : HasCoordinateGradientAt f x g)
    (hne : ∀ᶠ z in 𝓝[≠] x, z ∈ _root_.effectiveDomain Set.univ f ∧ f z ≠ ⊥) :
    HasFDerivAt (fun y ↦ (f y).toReal) (dotProductStrongDual g) x := by
  have hx := (coordinateDifferentiableAt_iff_is_differentiable_at.mp ⟨g, hg, hne⟩).1
  have hfilter :
      nhdsWithin x ({z | z ≠ x} ∩ _root_.effectiveDomain Set.univ f) = 𝓝[≠] x :=
    nhdsWithin_inter_of_mem' (hne.mono fun _ hz => hz.1)
  apply (hasFDerivAt_toReal_iff_tendsto_ereal_remainder hx _).mpr
  have hlim : Filter.Tendsto (coordinateGradientErrorQuotient f x g)
      (nhdsWithin x ({z | z ≠ x} ∩ _root_.effectiveDomain Set.univ f)) (nhds 0) := hg.2.2
  have hq : coordinateGradientErrorQuotient f x g =
      fun y => ((f y - f x).toReal - g ⬝ᵥ (y - x)) / ‖y - x‖ := rfl
  simpa only [hq, dotProductStrongDual_apply, hfilter] using hlim

/-- A finite-neighborhood coordinate gradient witness is uniquely determined by the
Fréchet derivative of the real representative. -/
theorem HasCoordinateGradientAt.eq_euclideanGradientAt {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x g : Fin n → ℝ}
    (hg : HasCoordinateGradientAt f x g)
    (hne : ∀ᶠ z in 𝓝[≠] x, z ∈ _root_.effectiveDomain Set.univ f ∧ f z ≠ ⊥) :
    g = euclideanGradientAt (fun y ↦ (f y).toReal) x := by
  funext j
  have h := congrArg (fun L : StrongDual ℝ (Fin n → ℝ) => L (Pi.single j 1))
    (hg.hasFDerivAt hne).fderiv
  simpa only [euclideanGradientAt, dotProductStrongDual_apply, dotProduct_single_one] using h.symm

/-- The selected coordinate gradient is the gradient of the real representative. -/
theorem coordinateGradientAt_eq_euclideanGradientAt {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} (h : CoordinateDifferentiableAt f x) :
    coordinateGradientAt h = euclideanGradientAt (fun y ↦ (f y).toReal) x :=
  h.hasCoordinateGradientAt.eq_euclideanGradientAt (Classical.choose_spec h).2

end ERealFunction
