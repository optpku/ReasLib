/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Instances.EReal.Lemmas
import ReasLib.Analysis.Normed.StrongDual

/-!
# Fenchel conjugates on the continuous dual

On a real normed space, the continuous-dual Fenchel conjugate is the
restriction of the algebraic-dual conjugate to continuous linear functionals.
It is convex and lower semicontinuous for the operator norm topology. If a
real-valued function satisfies `f x ≤ f 0 + L * ‖x‖`, the finite-value domain
of its conjugate lies in the closed dual ball of radius `L` centered at zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
-/

@[expose] public section

universe u

open scoped NNReal

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fenchel conjugate on the continuous dual, obtained by restricting the algebraic-dual
conjugate along the canonical map from continuous linear functionals to linear functionals. -/
noncomputable abbrev conjugate_function_strongDual (f : E → EReal) : StrongDual ℝ E → EReal :=
  fun y ↦ conjugate_function f y

/-- Evaluating the continuous-dual Fenchel conjugate agrees with evaluating the algebraic-dual
conjugate at the underlying linear functional. -/
@[simp] theorem conjugate_function_strongDual_apply (f : E → EReal) (y : StrongDual ℝ E) :
    conjugate_function_strongDual f y = conjugate_function f y :=
  rfl

/-- The Fenchel conjugate of a real-valued function on a real normed space, obtained by coercing
its values to `EReal` and restricting the algebraic-dual conjugate to the continuous dual. -/
noncomputable abbrev strongFenchelConjugate (f : E → ℝ) : StrongDual ℝ E → EReal :=
  conjugate_function_strongDual (fun x ↦ (f x : EReal))

/-- Evaluating the continuous-dual Fenchel conjugate of a real-valued function `f` at `s`
gives the supremum of the extended-real differences `(s x : EReal) - (f x : EReal)`. -/
@[simp] theorem strongFenchelConjugate_apply (f : E → ℝ) (s : StrongDual ℝ E) :
    strongFenchelConjugate f s = ⨆ x : E, (s x : EReal) - (f x : EReal) :=
  conjugate_function_apply (fun x ↦ (f x : EReal)) s.toLinearMap

/-- If `f x ≤ f 0 + L * ‖x‖` and `u` is a unit vector, then along natural multiples of
`u` the Fenchel maximand is bounded below by the affine function with slope `s u - L`. -/
private lemma fenchel_maximand_nat_smul_lower_bound
    (f : E → ℝ) (L : NNReal) (hgrowth : ∀ x : E, f x ≤ f 0 + (L : ℝ) * ‖x‖)
    {s : StrongDual ℝ E} {u : E} (hu : ‖u‖ = 1) (n : ℕ) :
    ((n : ℝ) * (s u - L) - f 0) ≤ s ((n : ℝ) • u) - f ((n : ℝ) • u) := by
  -- The growth bound turns `f ((n : ℝ) • u)` into an affine upper bound in `n`.
  have hnorm : ‖((n : ℝ) • u : E)‖ = (n : ℝ) := by
    rw [norm_smul, hu, Real.norm_of_nonneg (by positivity), mul_one]
  have hgrowth' : f ((n : ℝ) • u) ≤ f 0 + (n : ℝ) * (L : ℝ) := by
    simpa [hnorm, mul_comm, mul_left_comm, mul_assoc] using hgrowth ((n : ℝ) • u)
  -- Linearity identifies the dual pairing along the ray with scalar multiplication by `n`.
  have hsmap : s ((n : ℝ) • u) = (n : ℝ) * s u := by
    simp [smul_eq_mul]
  rw [hsmap]
  linarith

/-- If `f x ≤ f 0 + L * ‖x‖` and the continuous linear functional `s` evaluates
strictly above `L` on a unit vector, then the Fenchel conjugate of `f` is `⊤` at `s`. -/
theorem strongFenchelConjugate_eq_top_of_unit_apply_gt
    (f : E → ℝ) (L : NNReal) (hgrowth : ∀ x : E, f x ≤ f 0 + (L : ℝ) * ‖x‖)
    {s : StrongDual ℝ E} {u : E} (hu : ‖u‖ = 1) (hsu : (L : ℝ) < s u) :
    strongFenchelConjugate f s = ⊤ := by
  apply le_antisymm le_top
  -- It suffices to show that every real number lies below the defining supremum.
  refine (EReal.ge_of_forall_gt_iff_ge).1 ?_
  intro z _
  have hslope : 0 < s u - L := by
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((z + f 0) / (s u - L))
  have hlarge : z < (n : ℝ) * (s u - L) - f 0 := by
    have hmul : z + f 0 < (n : ℝ) * (s u - L) := by
      exact (div_lt_iff₀ hslope).mp hn
    linarith
  have hbound : ((n : ℝ) * (s u - L) - f 0) ≤ s ((n : ℝ) • u) - f ((n : ℝ) • u) :=
    fenchel_maximand_nat_smul_lower_bound f L hgrowth (s := s) (u := u) hu n
  rw [strongFenchelConjugate_apply]
  refine le_iSup_of_le ((n : ℝ) • u) ?_
  have hreal : z ≤ s ((n : ℝ) • u) - f ((n : ℝ) • u) :=
    (lt_of_lt_of_le hlarge hbound).le
  rw [← EReal.coe_sub]
  exact_mod_cast hreal

/-- If `f x ≤ f 0 + L * ‖x‖` for all `x`, the finite-value domain of the continuous-dual
Fenchel conjugate of `f` is contained in the closed dual ball of radius `L` centered at zero. -/
theorem finite_domain_strongFenchelConjugate_subset_closedBall
    (f : E → ℝ) (L : NNReal) (hgrowth : ∀ x : E, f x ≤ f 0 + (L : ℝ) * ‖x‖) :
    finite_domain (strongFenchelConjugate f) ⊆ Metric.closedBall 0 L := by
  intro s hs
  rw [mem_closedBall_zero_iff]
  by_contra hs_out
  have hs_fin : strongFenchelConjugate f s ≠ ⊤ ∧ strongFenchelConjugate f s ≠ ⊥ :=
    mem_finite_domain_iff.mp hs
  -- A norm gap above `L` produces a unit ray on which the maximand has positive slope.
  have hLt : (L : ℝ) < ‖s‖ := lt_of_not_ge hs_out
  obtain ⟨u, hu, hsu⟩ := StrongDual.exists_unit_apply_gt_of_lt_norm hLt
  have htop : strongFenchelConjugate f s = ⊤ :=
    strongFenchelConjugate_eq_top_of_unit_apply_gt f L hgrowth hu hsu
  exact hs_fin.1 htop

/-- If `f x ≤ f 0 + L * ‖x‖` for all `x`, the finite-value domain of the continuous-dual
Fenchel conjugate of `f` is bounded. -/
theorem isBounded_finite_domain_strongFenchelConjugate
    (f : E → ℝ) (L : NNReal) (hgrowth : ∀ x : E, f x ≤ f 0 + (L : ℝ) * ‖x‖) :
    Bornology.IsBounded (finite_domain (strongFenchelConjugate f)) := by
  -- The previous theorem places the domain inside a closed ball, and closed balls are bounded.
  exact Metric.isBounded_closedBall.subset
    (finite_domain_strongFenchelConjugate_subset_closedBall f L hgrowth)

/-- The Fenchel conjugate on the continuous dual of a real normed space is lower
semicontinuous and convex. -/
theorem conjugateFunctionStrongDual_closedConvex (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_strongDual f) ∧
      is_convex_function (conjugate_function_strongDual f) := by
  let evalSlice : E → StrongDual ℝ E → EReal := fun x y ↦ (y x : EReal)
  have isConvexFunctionERealConst :
      ∀ c : EReal, is_convex_function (fun _ : StrongDual ℝ E ↦ c) := by
    intro c
    by_cases hbot : c = ⊥
    · rw [hbot, is_convex_function_iff_convex_real_epigraph]
      have hEpigraph :
          {p : StrongDual ℝ E × ℝ | (⊥ : EReal) ≤ (p.2 : EReal)} = Set.univ := by
        ext p
        simp
      rw [hEpigraph]
      exact (convex_univ : Convex ℝ (Set.univ : Set (StrongDual ℝ E × ℝ)))
    by_cases htop : c = ⊤
    · rw [htop, is_convex_function_iff_convex_real_epigraph]
      have hEpigraph :
          {p : StrongDual ℝ E × ℝ | (⊤ : EReal) ≤ (p.2 : EReal)} =
            (∅ : Set (StrongDual ℝ E × ℝ)) := by
        ext p
        simp
      rw [hEpigraph]
      exact (convex_empty : Convex ℝ (∅ : Set (StrongDual ℝ E × ℝ)))
    have hfinite : c = (((c.toReal : ℝ)) : EReal) := by
      symm
      exact EReal.coe_toReal htop hbot
    rw [hfinite, is_convex_function_iff_convex_real_epigraph]
    have hEpigraph :
        {p : StrongDual ℝ E × ℝ | (((c.toReal : ℝ) : EReal)) ≤ (p.2 : EReal)} =
          Set.univ ×ˢ Set.Ici c.toReal := by
      ext p
      simp
    rw [hEpigraph]
    exact convex_univ.prod (convex_Ici _)
  have affineEvalSubRealClosedConvex :
      ∀ x : E, ∀ c : ℝ,
        LowerSemicontinuous (fun y : StrongDual ℝ E ↦ (((y x - c : ℝ) : EReal))) ∧
          is_convex_function (fun y : StrongDual ℝ E ↦ (((y x - c : ℝ) : EReal))) := by
    intro x c
    constructor
    · have hEvalCont : Continuous (fun y : StrongDual ℝ E ↦ y x) := by
        simpa using! (ContinuousLinearMap.apply ℝ ℝ x).continuous
      have hCont : Continuous (fun y : StrongDual ℝ E ↦ (((y x - c : ℝ) : EReal))) := by
        exact (continuous_coe_real_ereal.comp (hEvalCont.sub continuous_const))
      exact hCont.lowerSemicontinuous
    · have hConst :
          is_convex_function (fun _ : StrongDual ℝ E ↦ (((-c : ℝ) : EReal))) :=
        isConvexFunctionERealConst (((-c : ℝ) : EReal))
      have hSum :
          is_convex_function
            ((fun y : StrongDual ℝ E ↦ (((y x : ℝ) : EReal))) +
              fun _ : StrongDual ℝ E ↦ (((-c : ℝ) : EReal))) := by
        exact
          is_convex_function_pointwise_add
            (by
              rw [is_convex_function_iff_convex_real_epigraph]
              simpa [Set.ofPred_and, Set.mem_univ] using
                (show Convex ℝ {p : StrongDual ℝ E × ℝ | p.1 ∈ Set.univ ∧ p.1 x ≤ p.2} from
                  (LinearMap.convexOn ((ContinuousLinearMap.apply ℝ ℝ x).toLinearMap)
                    convex_univ).convex_epigraph))
            hConst
            (fun y ↦ by simp)
            (fun y ↦ by simp)
      simpa [Pi.add_apply, sub_eq_add_neg] using hSum
  have affineEvalMinusValueClosedConvex :
      ∀ x : E,
        LowerSemicontinuous (fun y : StrongDual ℝ E ↦ (evalSlice x y - f x)) ∧
          is_convex_function (fun y : StrongDual ℝ E ↦ (evalSlice x y - f x)) := by
    intro x
    by_cases hbot : f x = ⊥
    · simpa [evalSlice, hbot] using
        (show LowerSemicontinuous (fun _ : StrongDual ℝ E ↦ (⊤ : EReal)) ∧
            is_convex_function (fun _ : StrongDual ℝ E ↦ (⊤ : EReal)) from
          ⟨lowerSemicontinuous_const, isConvexFunctionERealConst ⊤⟩)
    by_cases htop : f x = ⊤
    · simpa [evalSlice, htop] using
        (show LowerSemicontinuous (fun _ : StrongDual ℝ E ↦ (⊥ : EReal)) ∧
            is_convex_function (fun _ : StrongDual ℝ E ↦ (⊥ : EReal)) from
          ⟨lowerSemicontinuous_const, isConvexFunctionERealConst ⊥⟩)
    have hfinite : f x = ((((f x).toReal : ℝ)) : EReal) := by
      symm
      exact EReal.coe_toReal htop hbot
    rw [hfinite]
    simpa [evalSlice, EReal.coe_sub] using affineEvalSubRealClosedConvex x (f x).toReal
  have hrepr :
      conjugate_function_strongDual f = fun y ↦ ⨆ x : E, (evalSlice x y - f x) := by
    funext y
    rw [conjugate_function_strongDual_apply, conjugate_function_apply, sSup_range]
    simp [evalSlice]
  rw [hrepr]
  constructor
  · exact lowerSemicontinuous_iSup fun x ↦ (affineEvalMinusValueClosedConvex x).1
  · exact is_convex_function_iSup fun x ↦ (affineEvalMinusValueClosedConvex x).2

end
