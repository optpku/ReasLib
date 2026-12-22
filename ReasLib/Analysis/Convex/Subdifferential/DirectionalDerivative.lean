/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.EffectiveDomainInterior
public import ReasLib.Analysis.Convex.Separation
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
public import ReasLib.Lean.PrivateAccess
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
public meta import Mathlib.Tactic.Eqns

/-!
Compatibility interface for subgradient representations of directional derivatives.
The reusable results are provided by
`ReasLib.Analysis.Convex.SubgradientDirectionalDerivative`.
-/

@[expose] public section

/-- The supremum of the evaluations on `d` of the slopes satisfying the
supporting inequality for `f` at `x`. -/
noncomputable def subdifferentialSupportAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x d : E) : EReal :=
  SupportFunction.support_function (subgradientInequalitySet f x) (Module.Dual.eval ℝ E d)

/-- The support of the supporting slopes is the algebraic support function evaluated at
the dual evaluation map for the direction. -/
theorem subdifferentialSupportAt_eq_support_function {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x d : E) :
    subdifferentialSupportAt f x d =
      SupportFunction.support_function (subgradientInequalitySet f x) (Module.Dual.eval ℝ E d) :=
  rfl

/-- The support value is the supremum of evaluations of supporting slopes on the direction. -/
theorem subdifferentialSupportAt_eq_sSup {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x d : E) :
    subdifferentialSupportAt f x d =
      sSup ((fun g : Module.Dual ℝ E => (g d : EReal)) '' subgradientInequalitySet f x) :=
  rfl

attribute [eqns subdifferentialSupportAt_eq_sSup] subdifferentialSupportAt

-- Proof sketch: evaluate the subgradient inequality at the displaced point `x + t • d`; after
-- dividing by the positive scalar `t`, every positive-step difference quotient is bounded below by
-- the pairing `⟨g, d⟩`. Taking the supremum over short steps and then the infimum over step
-- radii preserves this lower bound.
/-- For a proper convex function, a slope `g` satisfying the supporting inequality at `x`
bounds the upper directional derivative from below by `g d` in every direction `d`. -/
theorem le_upperDirectionalDerivative_of_mem_subdifferential {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {x : Fin n → ℝ} (g : Module.Dual ℝ (Fin n → ℝ))
    (hg : g ∈ subgradientInequalitySet f x) (d : Fin n → ℝ) :
    ((g d : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x d := by
  have hxBot : f x ≠ (⊥ : EReal) := hf.2.2 x (by simp)
  have hxTop : f x ≠ (⊤ : EReal) := by
    obtain ⟨z0, hz0⟩ := properConvexFunctionOn_effectiveDomain_nonempty hf
    intro hxTop
    have hz0_ne_top :
        f z0 ≠ (⊤ : EReal) :=
      mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hz0
    have hineq : f z0 ≥ f x + ((g (z0 - x) : ℝ) : EReal) := hg z0
    have htop_le : (⊤ : EReal) ≤ f z0 := by
      have htop_rhs : f x + ((g (z0 - x) : ℝ) : EReal) = (⊤ : EReal) := by
        rw [hxTop]
        simpa using (EReal.top_add_coe (g (z0 - x)))
      exact htop_rhs ▸ hineq
    exact hz0_ne_top (top_le_iff.mp htop_le)
  have hquot_lower :
      ∀ {t : ℝ}, 0 < t →
        ((g d : ℝ) : EReal) ≤ (f (x + t • d) - f x) / (t : EReal) := by
    intro t ht
    have hsub :
        f (x + t • d) ≥ f x + (((t * g d : ℝ) : ℝ) : EReal) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hg (x + t • d)
    have hnum :
        ((((t * g d : ℝ) : ℝ) : EReal)) ≤ f (x + t • d) - f x := by
      exact
        (EReal.le_sub_iff_add_le
          (a := (((t * g d : ℝ) : ℝ) : EReal))
          (b := f x) (c := f (x + t • d))
          (Or.inl hxBot) (Or.inl hxTop)).2
          (by simpa [add_assoc, add_left_comm, add_comm] using hsub)
    have hdiv :
        ((((t * g d : ℝ) : ℝ) : EReal) / (t : EReal)) ≤
          (f (x + t • d) - f x) / (t : EReal) :=
      EReal.div_le_div_right_of_nonneg
        (by exact_mod_cast (le_of_lt ht) : (0 : EReal) ≤ (t : EReal)) hnum
    have hleft :
        ((((t * g d : ℝ) : ℝ) : EReal) / (t : EReal)) = ((g d : ℝ) : EReal) := by
      rw [← EReal.coe_div]
      field_simp [ne_of_gt ht]
    exact hleft ▸ hdiv
  let A : Set EReal :=
    (Set.Ioi (0 : ℝ)).image fun a : ℝ =>
      sSup {q : EReal | ∃ t : ℝ, 0 < t ∧ t < a ∧ q = (f (x + t • d) - f x) / (t : EReal)}
  have hA_nonempty : A.Nonempty := by
    refine ⟨sSup {q : EReal | ∃ t : ℝ, 0 < t ∧ t < (1 : ℝ) ∧
      q = (f (x + t • d) - f x) / (t : EReal)}, ?_⟩
    exact ⟨1, by norm_num, rfl⟩
  have hleA : ∀ b ∈ A, ((g d : ℝ) : EReal) ≤ b := by
    intro b hb
    rcases hb with ⟨a, ha, rfl⟩
    have ha0 : 0 < a := by simpa using ha
    have hhalf_pos : 0 < a / 2 := by linarith
    have hhalf_lt : a / 2 < a := by linarith
    exact le_trans (hquot_lower hhalf_pos) (le_sSup ⟨a / 2, hhalf_pos, hhalf_lt, rfl⟩)
  change ((g d : ℝ) : EReal) ≤ sInf A
  exact le_csInf hA_nonempty hleA

-- Proof sketch: every subgradient `g ∈ ∂f(x)` contributes the lower bound `⟪g, d⟫ ≤ f'(x; d)`;
-- taking the supremum over all such pairings yields the support-function lower bound.
/-- For a proper convex function, the support of the slopes satisfying the supporting
inequality at `x` is bounded above by the upper directional derivative in each direction. -/
theorem subdifferentialSupportAt_le_upperDirectionalDerivative {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {x : Fin n → ℝ} (d : Fin n → ℝ) :
    subdifferentialSupportAt f x d ≤ upperDirectionalDerivativeAt f x d := by
  rw [subdifferentialSupportAt_eq_sSup]
  refine sSup_le ?_
  rintro _ ⟨g, hg, rfl⟩
  exact le_upperDirectionalDerivative_of_mem_subdifferential f hf g hg d
