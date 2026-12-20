/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.DomainGeometry
public import ReasLib.Analysis.Convex.LineSlice
public import ReasLib.Analysis.Convex.RecessionFunction.FeasibleRay
public import ReasLib.Order.Minimizer
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.Analysis.Calculus.ERealDirectionalDerivative
import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
import Mathlib.Tactic.Linarith

/-!
# Fenchel conjugates and minimum attainment

For a closed proper convex function, attainment of the infimum on every nondegenerate
affine line puts zero in the closure of the Fenchel conjugate's effective domain.
If the global infimum is unattained, the conjugate has no subgradient at zero,
which also excludes zero from the relative interior of its domain.

When the primal objective has a real lower bound and no minimizer, the conjugate
has upper directional derivatives of negative and positive infinity at zero in
a pair of opposite directions. When zero lies in the closure of the conjugate's
domain outside its relative interior, the primal recession function is zero in
some nonzero direction and strictly positive in the opposite direction.
-/

public section

namespace ERealFunction

private theorem no_finOne_line_min_of_strict_ray {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x0 y0 : Fin n → ℝ)
    (hx0 : x0 ∈ effective_domain f)
    (ε : ℝ) (hε : 0 < ε)
    (hRay :
      ∀ lam : ℝ, 0 ≤ lam →
        ∀ x ∈ effective_domain f,
          f (x + lam • y0) ≤ f x - ((lam * ε : ℝ) : EReal)) :
    ¬ ∃ uBar : Fin 1 → ℝ,
      f (x0 + (uBar 0) • y0) = ⨅ u : Fin 1 → ℝ, f (x0 + (u 0) • y0) := by
  rintro ⟨uBar, huBar⟩
  have hx0_top : f x0 < (⊤ : EReal) := by
    exact hx0
  have hmin_le_x0 :
      f (x0 + (uBar 0) • y0) ≤ f x0 := by
    -- Compare the alleged minimizer with the original anchor point `x0` on the same line.
    calc
      f (x0 + (uBar 0) • y0) = ⨅ u : Fin 1 → ℝ, f (x0 + (u 0) • y0) := huBar
      _ ≤ f (x0 + ((Function.const (Fin 1) (0 : ℝ)) 0) • y0) := by
        exact iInf_le (fun u : Fin 1 → ℝ => f (x0 + (u 0) • y0)) (Function.const (Fin 1) (0 : ℝ))
      _ = f x0 := by simp [Function.const]
  have huDom :
      x0 + (uBar 0) • y0 ∈ effective_domain f := by
    have hu_top : f (x0 + (uBar 0) • y0) < (⊤ : EReal) := lt_of_le_of_lt hmin_le_x0 hx0_top
    exact hu_top
  have hnext_le :
      f (x0 + ((uBar 0 + 1) : ℝ) • y0) ≤
        f (x0 + (uBar 0) • y0) - ((1 * ε : ℝ) : EReal) := by
    -- Shift the strict-ray estimate to start at the minimizing point itself.
    simpa [one_smul, one_mul, add_smul, add_assoc, add_left_comm, add_comm] using
      hRay 1 (by norm_num) (x0 + (uBar 0) • y0) huDom
  have hmin_le_next :
      f (x0 + (uBar 0) • y0) ≤ f (x0 + ((uBar 0 + 1) : ℝ) • y0) := by
    -- Since `uBar` realizes the infimum, it cannot exceed the value at the shifted parameter.
    calc
      f (x0 + (uBar 0) • y0) = ⨅ u : Fin 1 → ℝ, f (x0 + (u 0) • y0) := huBar
      _ ≤ f (x0 + ((Function.const (Fin 1) (uBar 0 + 1)) 0) • y0) := by
        exact
          iInf_le (fun u : Fin 1 → ℝ => f (x0 + (u 0) • y0))
            (Function.const (Fin 1) (uBar 0 + 1))
      _ = f (x0 + ((uBar 0 + 1) : ℝ) • y0) := by simp [Function.const]
  have hu_top : f (x0 + (uBar 0) • y0) ≠ (⊤ : EReal) :=
    lt_top_iff_ne_top.mp (by
      exact huDom)
  have hu_bot : f (x0 + (uBar 0) • y0) ≠ (⊥ : EReal) :=
    hproper.2.2 (x0 + (uBar 0) • y0) (by simp)
  have hdrop_lt :
      f (x0 + (uBar 0) • y0) - ((1 * ε : ℝ) : EReal) <
        f (x0 + (uBar 0) • y0) := by
    -- Subtracting a positive real from a finite extended-real value is strictly decreasing.
    have hvalue_coe :
        ((((f (x0 + (uBar 0) • y0)).toReal : ℝ) : EReal)) =
          f (x0 + (uBar 0) • y0) := by
      simpa using EReal.coe_toReal (x := f (x0 + (uBar 0) • y0)) hu_top hu_bot
    have hlt_real :
        (f (x0 + (uBar 0) • y0)).toReal - (1 * ε : ℝ) <
          (f (x0 + (uBar 0) • y0)).toReal := by
      linarith
    have hlt_coe :
        ((((f (x0 + (uBar 0) • y0)).toReal - (1 * ε : ℝ) : ℝ) : EReal)) <
          ((((f (x0 + (uBar 0) • y0)).toReal : ℝ) : EReal)) := by
      exact EReal.coe_lt_coe_iff.2 hlt_real
    simpa [hvalue_coe, sub_eq_add_neg, one_mul] using hlt_coe
  exact (not_le_of_gt hdrop_lt) (le_trans hmin_le_next hnext_le)

/-- If a closed proper convex objective attains its infimum on each nondegenerate
affine line, the origin belongs to the closure of the effective domain of its Fenchel conjugate. -/
theorem zero_mem_closure_conjugate_domain_of_line_attainment {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hline : Function.HasLinewiseInfimumAttainment f) :
    (0 : Fin n → ℝ) ∈
      closure (effective_domain (ERealConvex.fenchelConjugate f)) := by
  classical
  by_contra hnot
  have htest :
      (0 : Fin n → ℝ) ∈ closure (effective_domain (ERealConvex.fenchelConjugate f)) ↔
        ∀ y, 0 ≤ recessionFunctionEReal f y := by
    simpa using (ERealConvex.mem_conjugateDomain_iff_recession_sub_dotProduct f hclosed hproper 0).1
  obtain ⟨y, hy⟩ : ∃ y, recessionFunctionEReal f y < 0 := by
    simpa only [not_forall, not_le] using (mt htest.mpr hnot)
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hy.not_ge
    change (0 : EReal) ≤ sSup _
    obtain ⟨x, hx⟩ := properConvexFunctionOn_effectiveDomain_nonempty hproper
    have hx' : x ∈ effective_domain f := effectiveDomain_univ_eq_effective_domain f ▸ hx
    have hxval : 0 = f (x + 0) - f x := by
      have hcoe := EReal.coe_toReal hx'.ne (hproper.2.2 x (Set.mem_univ x))
      rw [add_zero, ← hcoe, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    exact le_sSup ⟨x, hx', hxval⟩
  obtain ⟨a, hya, ha⟩ := EReal.exists_between_coe_real hy
  have ha' : a < 0 := EReal.coe_neg'.1 ha
  let D := effective_domain (ERealConvex.fenchelConjugate f)
  have hpStar := proper_fenchelConjugate_of_proper n hproper
  have hDne : D.Nonempty := by
    change (effective_domain (ERealConvex.fenchelConjugate f)).Nonempty
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hpStar
  have hDconv : Convex ℝ D := by
    change Convex ℝ (effective_domain (ERealConvex.fenchelConjugate f))
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact effectiveDomain_convex hpStar.1
  have hsupp : SupportFunction.coordinate D = recessionFunctionEReal f :=
    ERealConvex.support_domain_conjugate_eq_recession f hproper hclosed
  have hhom := (SupportFunction.coordinate_closedProperConvex_posHom D hDne hDconv).2.2
  have hRay : ∀ t : ℝ, 0 ≤ t →
      ∀ x ∈ effective_domain f, f (x + t • y) ≤ f x - ((t * (-a) : ℝ) : EReal) := by
    intro t ht x hx
    rcases eq_or_lt_of_le ht with ht | ht
    · simp [← ht]
    have hscaled : recessionFunctionEReal f (t • y) ≤ ((t * a : ℝ) : EReal) := by
      calc
        recessionFunctionEReal f (t • y) = (t : EReal) * recessionFunctionEReal f y := by
          simpa only [hsupp, EReal.real_smul_def] using hhom y t ht
        _ ≤ (t : EReal) * (a : EReal) :=
          mul_le_mul_of_nonneg_left hya.le (EReal.coe_nonneg.mpr ht.le)
        _ = _ := (EReal.coe_mul _ _).symm
    have hdiff := (recessionFunctionEReal_le_iff f (t • y) _).1 hscaled x hx
    have hle := (EReal.sub_le_iff_le_add
      (a := f (x + t • y)) (b := f x) (c := ((t * a : ℝ) : EReal))
      (Or.inl (hproper.2.2 x (Set.mem_univ x))) (Or.inl hx.ne)).1 hdiff
    simpa only [sub_eq_add_neg, mul_neg, EReal.coe_neg, neg_neg, add_comm] using hle
  obtain ⟨x₀, hx₀⟩ := properConvexFunctionOn_effectiveDomain_nonempty hproper
  have hx : x₀ ∈ effective_domain f := effectiveDomain_univ_eq_effective_domain f ▸ hx₀
  exact no_finOne_line_min_of_strict_ray f hproper x₀ y hx (-a) (neg_pos.mpr ha') hRay
    ((Function.line_attainment_iff_finOne f x₀ y).1 (hline x₀ y hy0))

/-- A closed proper convex objective with no global minimizer has no supporting slope
for its Fenchel conjugate at the origin. -/
theorem conjugate_zero_subgradients_empty_of_no_min {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hNoMinSet : ¬ (unconstrained_problem_solutions f).Nonempty) :
    ¬ Set.Nonempty (subgradientInequalitySet (ERealConvex.fenchelConjugate f) 0) := by
  rintro ⟨g, hg⟩
  let x := (dotProductEquiv ℝ (Fin n)).symm g
  have hx : IsEuclideanSubgradientAt (ERealConvex.fenchelConjugate f) 0 x := by
    simpa [IsEuclideanSubgradientAt, x] using hg
  have hz := (euclidean_subgradient_fenchelConjugate_iff f hclosed hproper x 0).1 hx
  exact hNoMinSet ⟨x, mem_unconstrained_problem_solutions_iff_forall_le.mpr (by
    simpa [IsEuclideanSubgradientAt, subgradientInequalitySet, SatisfiesSubgradientInequality] using hz)⟩

/-- If a closed proper convex objective attains every line infimum but fails to attain
its global infimum, its minimizer set is empty and the origin belongs to the closure of the
conjugate's effective domain outside its relative interior. -/
theorem conjugate_boundary_of_line_attainment_of_no_min {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hline : Function.HasLinewiseInfimumAttainment f)
    (hnoMin : ¬ ∃ xBar : Fin n → ℝ, f xBar = (⨅ x, f x)) :
    (0 : Fin n → ℝ) ∈
        closure (effective_domain (ERealConvex.fenchelConjugate f)) ∧
      (0 : Fin n → ℝ) ∉
        intrinsicInterior ℝ
          (effective_domain (ERealConvex.fenchelConjugate f)) ∧
      ¬ (unconstrained_problem_solutions f).Nonempty := by
  have hNoMinSet : ¬ (unconstrained_problem_solutions f).Nonempty := by
    rintro ⟨x, hx⟩
    exact hnoMin ⟨x, le_antisymm (le_iInf (mem_unconstrained_problem_solutions_iff_forall_le.mp hx))
      (iInf_le f x)⟩
  refine ⟨zero_mem_closure_conjugate_domain_of_line_attainment f hclosed hproper hline, ?_, hNoMinSet⟩
  intro hri
  have hpStar := proper_fenchelConjugate_of_proper n hproper
  have hri' : (0 : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n
      (_root_.effectiveDomain Set.univ (ERealConvex.fenchelConjugate f)) := by
    rwa [euclideanRelativeInterior_fin_eq_intrinsicInterior, effectiveDomain_univ_eq_effective_domain]
  exact conjugate_zero_subgradients_empty_of_no_min f hclosed hproper hNoMinSet
    (((ERealConvex.subdifferential_domain_spec _ hpStar 0).2.1 hri').1)

/-- If a closed proper convex objective is bounded below by a real number and has no
global minimizer, its Fenchel conjugate at the origin has upper directional derivative
`−∞` in some direction and `+∞` in the opposite direction. -/
theorem exists_conjugate_directional_bot_and_opposite_top
    {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hLower : HasRealLowerBoundOn f Set.univ)
    (hNoMinSet : ¬ (unconstrained_problem_solutions f).Nonempty) :
    ∃ y : Fin n → ℝ,
      upperDirectionalDerivativeAt (ERealConvex.fenchelConjugate f) 0 y = (⊥ : EReal) ∧
        upperDirectionalDerivativeAt (ERealConvex.fenchelConjugate f) 0 (-y) = (⊤ : EReal) := by
  have hpStar := proper_fenchelConjugate_of_proper n hproper
  obtain ⟨m, hm⟩ := hLower
  have hmin : (m : EReal) ≤ ⨅ x, f x := le_iInf fun x => hm x (Set.mem_univ x)
  have htop : ERealConvex.fenchelConjugate f 0 ≠ ⊤ := by
    have hle : ERealConvex.fenchelConjugate f 0 ≤ (-m : ℝ) := by
      rw [fenchelConjugate_zero_eq_neg_iInf, EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr hmin
    exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))
  exact ((ERealConvex.subdiff_or_directional_infinite _ hpStar.1 0
    ⟨htop, hpStar.2.2 0 (Set.mem_univ 0)⟩).2
    (conjugate_zero_subgradients_empty_of_no_min f hclosed hproper hNoMinSet)).1

private theorem exists_conjugate_directional_bot_of_no_min {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hLower : HasRealLowerBoundOn f Set.univ)
    (hnoMin : ¬ ∃ xBar : Fin n → ℝ, f xBar = (⨅ x, f x)) :
    ∃ y : Fin n → ℝ, upperDirectionalDerivativeAt (ERealConvex.fenchelConjugate f) 0 y = (⊥ : EReal) := by
  have hNoMinSet : ¬ (unconstrained_problem_solutions f).Nonempty := by
    rintro ⟨x, hx⟩
    exact hnoMin ⟨x, le_antisymm (le_iInf (mem_unconstrained_problem_solutions_iff_forall_le.mp hx))
      (iInf_le f x)⟩
  obtain ⟨y, hy, _⟩ :=
    exists_conjugate_directional_bot_and_opposite_top f hclosed hproper hLower hNoMinSet
  exact ⟨y, hy⟩

private theorem exists_nonconstant_recession_of_conjugate_boundary {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hClosure :
      (0 : Fin n → ℝ) ∈
        closure (effective_domain (ERealConvex.fenchelConjugate f)))
    (hNotRelativeInterior :
      (0 : Fin n → ℝ) ∉
        intrinsicInterior ℝ
          (effective_domain (ERealConvex.fenchelConjugate f))) :
    ∃ y : Fin n → ℝ, y ≠ 0 ∧ y ∈ recessionConeEReal f ∧ ¬ (recessionFunctionEReal f y = 0 ∧ recessionFunctionEReal f (-y) = 0) := by
  classical
  have htest := ERealConvex.mem_conjugateDomain_iff_recession_sub_dotProduct f hclosed hproper 0
  have hNonneg : ∀ z, 0 ≤ recessionFunctionEReal f z := by
    simpa using htest.1.mp hClosure
  have hri :
      (0 : Fin n → ℝ) ∈ intrinsicInterior ℝ (effective_domain (ERealConvex.fenchelConjugate f)) ↔
        ∀ z, ¬ (-(recessionFunctionEReal f (-z)) = recessionFunctionEReal f z ∧
          recessionFunctionEReal f z = 0) → 0 < recessionFunctionEReal f z := by
    simpa using htest.2.1
  by_contra hnone
  apply hNotRelativeInterior
  refine hri.mpr fun z hz => ?_
  by_contra hle
  have hrec : z ∈ recessionConeEReal f := le_of_not_gt hle
  have hz₀ : recessionFunctionEReal f z = 0 :=
    le_antisymm (show recessionFunctionEReal f z ≤ 0 from hrec) (hNonneg z)
  have hneg : recessionFunctionEReal f (-z) ≠ 0 := by
    intro h
    exact hz ⟨by rw [h, hz₀, neg_zero], hz₀⟩
  have hz_ne : z ≠ 0 := by
    rintro rfl
    exact hneg (by simpa using hz₀)
  exact hnone ⟨z, hz_ne, hrec, fun h => hneg h.2⟩

/-- If the origin is in the closure of the conjugate's effective domain and outside its
relative interior, the primal recession function vanishes in some nonzero direction and
is strictly positive in the opposite direction. -/
theorem exists_asymmetric_recession_of_conjugate_boundary {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hClosure :
      (0 : Fin n → ℝ) ∈
        closure (effective_domain (ERealConvex.fenchelConjugate f)))
    (hNotRelativeInterior :
      (0 : Fin n → ℝ) ∉
        intrinsicInterior ℝ
          (effective_domain (ERealConvex.fenchelConjugate f))) :
    ∃ y : Fin n → ℝ, y ≠ 0 ∧
      recessionFunctionEReal f y = 0 ∧ (0 : EReal) < recessionFunctionEReal f (-y) := by
  have htest := ERealConvex.mem_conjugateDomain_iff_recession_sub_dotProduct f hclosed hproper 0
  have hNonneg : ∀ z, 0 ≤ recessionFunctionEReal f z := by
    simpa using htest.1.mp hClosure
  obtain ⟨y, hy_ne, hyRec, hyNotConst⟩ :=
    exists_nonconstant_recession_of_conjugate_boundary f hclosed hproper hClosure hNotRelativeInterior
  have hyZero : recessionFunctionEReal f y = 0 :=
    le_antisymm (show recessionFunctionEReal f y ≤ 0 from hyRec) (hNonneg y)
  exact ⟨y, hy_ne, hyZero, lt_of_le_of_ne (hNonneg (-y)) (fun h => hyNotConst ⟨hyZero, h.symm⟩)⟩

end ERealFunction
