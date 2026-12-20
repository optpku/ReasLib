/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.OrthogonalGroup
public import ReasLib.Analysis.FunctionSymmetry.SymmetricFunction
public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Norm-dependent functions

An extended-real-valued function is norm-dependent if it factors through
the norm via a proper scalar profile that is infinite at negative
arguments. On a finite-dimensional Euclidean coordinate space with a
nonempty index type, this is equivalent to properness and invariance under
all orthogonal matrices. The equivalence uses the fact that vectors of
equal norm lie in the same orthogonal orbit.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

universe u

namespace Function

section

variable {E : Type u} [NormedAddCommGroup E]

/-- An extended-real-valued function is norm-dependent when it factors through the norm via a
proper scalar profile that equals `⊤` on negative arguments. -/
class IsNormDependent (f : E → EReal) : Prop where
  profile_exists :
    ∃ g : ℝ → EReal,
      IsProperExtendedRealFunction g ∧
        (∀ t : ℝ, t < 0 → g t = ⊤) ∧
          f = g ∘ norm

/-- A function is norm-dependent exactly when it admits a proper scalar profile on `ℝ` that equals
`⊤` on the negative ray and recovers the function by composition with the ambient norm. -/
theorem isNormDependent_iff_exists_profile (f : E → EReal) :
    IsNormDependent f ↔
      ∃ g : ℝ → EReal,
        IsProperExtendedRealFunction g ∧
          (∀ t : ℝ, t < 0 → g t = ⊤) ∧
            f = g ∘ norm := by
  constructor
  · intro hf
    exact hf.profile_exists
  · intro hf
    exact ⟨hf⟩

/-- The constant zero extended-real-valued function is norm-dependent. -/
instance IsNormDependent.zero_instance : IsNormDependent (fun _ : E ↦ (0 : EReal)) := by
  refine ⟨?_⟩
  -- Use the explicit scalar profile that is finite on the nonnegative ray and `⊤` on negatives.
  refine ⟨fun t ↦ if t < 0 then ⊤ else 0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · -- The profile never takes the value `-∞`.
      intro t
      by_cases ht : t < 0
      · simp [ht]
      · simp [ht]
    · -- Radius `0` is in the effective domain.
      refine ⟨0, ?_⟩
      simp [effective_domain]
  · -- By construction the profile is `⊤` on the negative ray.
    intro t ht
    simp [ht]
  · -- On norms, the profile reduces to the constant value `0`.
    funext x
    simp [Function.comp_apply, norm_nonneg]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- A norm-dependent function is proper because its scalar profile is proper and agrees with the
function on the nonnegative norm ray. -/
theorem IsNormDependent.isProper {f : E → EReal} (hf : IsNormDependent f) :
    IsProperExtendedRealFunction f := by
  rcases hf.profile_exists with ⟨g, hgProper, hg_neg, rfl⟩
  refine ⟨?_, ?_⟩
  · -- The ambient function never takes the value `-∞` because the scalar profile does not.
    intro x
    simpa [Function.comp_apply] using hgProper.ne_bot ‖x‖
  · -- A finite profile value occurs at some nonnegative radius, which we realize in the ambient
    -- space via `exists_norm_eq`.
    rcases hgProper.effective_domain_nonempty with ⟨r, hr⟩
    have hr_nonneg : 0 ≤ r := by
      by_contra hr_nonneg
      have htop : g r = ⊤ := hg_neg r (lt_of_not_ge hr_nonneg)
      simpa [effective_domain, htop] using hr
    rcases exists_norm_eq E hr_nonneg with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa [effective_domain, Function.comp_apply, hx] using hr

/-- A norm-dependent function is proper. -/
instance IsNormDependent.instIsProperExtendedRealFunction (f : E → EReal)
    [hf : IsNormDependent f] : IsProperExtendedRealFunction f :=
  hf.isProper

end

section

open WithLp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- A function symmetric under every orthogonal matrix is constant on Euclidean spheres. -/
lemma eq_of_same_norm_of_isSymmetricFunction {f : EuclideanSpace ℝ ι → EReal} (i0 : ι)
    (hsym : IsSymmetricFunction Set.univ (f ∘ toLp 2)) {x y : EuclideanSpace ℝ ι}
    (hxy : ‖x‖ = ‖y‖) :
    f x = f y := by
  rcases Matrix.orthogonalGroup.exists_smul_single_norm i0 x with ⟨A, hA⟩
  rcases Matrix.orthogonalGroup.exists_smul_single_norm i0 y with ⟨B, hB⟩
  -- Move both points to the same radius representative and use orthogonal invariance there.
  calc
    f x = (f ∘ toLp 2) (A • (Pi.single i0 ‖x‖ : ι → ℝ)) := by
      simpa [Function.comp_apply] using congrArg f hA.symm
    _ = (f ∘ toLp 2) (Pi.single i0 ‖x‖ : ι → ℝ) := by
      simpa using! hsym.map_smul A (by simp) _
    _ = (f ∘ toLp 2) (Pi.single i0 ‖y‖ : ι → ℝ) := by
      simp [hxy]
    _ = (f ∘ toLp 2) (B • (Pi.single i0 ‖y‖ : ι → ℝ)) := by
      simpa using! (hsym.map_smul B (by simp) _).symm
    _ = f y := by
      simpa [Function.comp_apply] using congrArg f hB

variable [Nonempty ι]

/-- An extended-real-valued function on a nonempty finite-dimensional Euclidean coordinate space
is norm-dependent exactly when its coordinate pullback is proper and invariant under every
orthogonal matrix. -/
theorem isNormDependent_iff_isSymmetricFunction (f : EuclideanSpace ℝ ι → EReal) :
    IsNormDependent f ↔ IsSymmetricFunction Set.univ (f ∘ toLp 2) := by
  classical
  let i0 : ι := Classical.choice ‹Nonempty ι›
  constructor
  · intro hf
    rcases hf.profile_exists with ⟨g, hgProper, hg_neg, hfg⟩
    refine
      { toIsProperExtendedRealFunction := ?_
        map_smul := ?_ }
    · refine ⟨?_, ?_⟩
      · -- Properness of `f ∘ toLp 2` inherits pointwise from the scalar profile.
        intro x
        simpa [hfg, Function.comp_apply] using hgProper.ne_bot ‖toLp 2 x‖
      · -- Realize a finite profile radius by a single-coordinate vector.
        rcases hgProper.effective_domain_nonempty with ⟨r, hr⟩
        have hr_nonneg : 0 ≤ r := by
          by_contra hr_nonneg
          have htop : g r = ⊤ := hg_neg r (lt_of_not_ge hr_nonneg)
          simpa [effective_domain, htop] using hr
        refine ⟨Pi.single i0 r, ?_⟩
        simpa [effective_domain, Function.comp_apply, hfg, Real.norm_of_nonneg hr_nonneg] using hr
    · intro A hA x
      -- Orthogonal matrices preserve the Euclidean norm, so the profile value is unchanged.
      rw [hfg]
      simp only [Function.comp_apply]
      congr 1
      exact Matrix.orthogonalGroup.norm_toLp_smul A x
  · intro hsym
    refine ⟨?_⟩
    refine ⟨fun t ↦ if t < 0 then ⊤ else f (toLp 2 (Pi.single i0 t)), ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · -- The constructed radial profile never attains `-∞`.
        intro t
        by_cases ht : t < 0
        · simp [ht]
        · have hne : f (toLp 2 (Pi.single i0 t : ι → ℝ)) ≠ ⊥ := hsym.ne_bot _
          simpa [ht] using hne
      · -- Use any finite point of `f ∘ toLp 2` and replace it by the radius representative with
        -- the same norm.
        rcases hsym.effective_domain_nonempty with ⟨u, hu⟩
        refine ⟨‖toLp 2 u‖, ?_⟩
        have hnonneg : ¬‖toLp 2 u‖ < 0 := not_lt.mpr (norm_nonneg _)
        have hsame :
            f (toLp 2 (Pi.single i0 ‖toLp 2 u‖ : ι → ℝ)) = f (toLp 2 u) :=
          eq_of_same_norm_of_isSymmetricFunction i0 hsym
            (x := toLp 2 (Pi.single i0 ‖toLp 2 u‖ : ι → ℝ)) (y := toLp 2 u)
            (by
              simpa using
                PiLp.norm_toLp_single (p := 2) (β := fun _ : ι ↦ ℝ) i0 ‖toLp 2 u‖)
        have hu_fin : f (toLp 2 u) < ⊤ := by
          simpa [effective_domain, Function.comp_apply] using hu
        have hrep_fin : f (toLp 2 (Pi.single i0 ‖toLp 2 u‖ : ι → ℝ)) < ⊤ := by
          rwa [hsame]
        simpa [effective_domain, hnonneg] using hrep_fin
    · -- By definition the profile is `⊤` on the negative ray.
      intro t ht
      simp [ht]
    · -- Evaluate the radial profile at `‖x‖` and compare with `f x` using sphere transitivity.
      funext x
      have hnonneg : ¬‖x‖ < 0 := not_lt.mpr (norm_nonneg _)
      have hsame :
          f (toLp 2 (Pi.single i0 ‖x‖ : ι → ℝ)) = f x :=
        eq_of_same_norm_of_isSymmetricFunction i0 hsym
          (x := toLp 2 (Pi.single i0 ‖x‖ : ι → ℝ)) (y := x)
          (by
            simpa using
              PiLp.norm_toLp_single (p := 2) (β := fun _ : ι ↦ ℝ) i0 ‖x‖)
      simpa [Function.comp_apply, hnonneg] using hsame.symm

end

end Function
