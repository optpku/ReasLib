/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.ConvexMultiplier
public import ReasLib.Analysis.Convex.Bifunction.ObjectiveSections
public import ReasLib.Analysis.Convex.Bifunction.PolyhedralMarginal
public import ReasLib.Analysis.Convex.ERealMinimizer
public import ReasLib.Data.EReal.SaddlePoint
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Data.EReal.Infimum
import ReasLib.Data.EReal.Supremum

/-!
# Perturbation Lagrangians and saddle points

The perturbation Lagrangian takes the infimum over perturbations of the
objective plus the multiplier pairing, with the decision held fixed.
For a closed proper jointly convex bifunction, a saddle point consists
of a supporting multiplier for the marginal value and a finite minimizer
of the zero-perturbation objective. An interior qualification or
polyhedrality with zero in the primal domain supplies a multiplier for
each such minimizer.

Matching primal and adjoint values at zero perturbation also certify a
saddle point, by the weak-duality bounds on the Lagrangian.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30.
-/

public section

namespace Bifunction

variable {m n : ℕ}

/-- The perturbation Lagrangian at a multiplier and decision is the infimum over
perturbations of the objective plus the real multiplier pairing. -/
@[expose] noncomputable def lagrangian (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) : EReal :=
  ⨅ u : Fin m → ℝ, F u x + ((dotProduct u uStar : ℝ) : EReal)

/-- Evaluating the perturbation Lagrangian gives the infimum of the shifted
fixed-decision section. -/
theorem lagrangian_apply (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    lagrangian F uStar x = ⨅ u : Fin m → ℝ, F u x + ((dotProduct u uStar : ℝ) : EReal) :=
  rfl

/-- The adjoint at zero dual perturbation is bounded above by the Lagrangian at any
fixed decision and the same multiplier. -/
theorem adjoint_zero_le_lagrangian
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    adjointOfConvexBifunction F 0 uStar ≤ lagrangian F.1 uStar x := by
  rw [lagrangian_apply]
  refine le_iInf fun u => ?_
  unfold adjointOfConvexBifunction
  have h := sInf_le (Set.mem_range_self (f := fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
    F.1 p.1 p.2 - (((p.2 ⬝ᵥ (0 : Fin n → ℝ) : ℝ) : EReal)) +
      (((p.1 ⬝ᵥ uStar : ℝ) : EReal))) (u, x))
  simpa using h

/-- Testing zero perturbation bounds the Lagrangian above by the objective at zero
perturbation for the same decision. -/
theorem lagrangian_le_objectiveAtZero (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    lagrangian F uStar x ≤ F 0 x := by
  rw [lagrangian_apply]
  simpa using iInf_le (fun u : Fin m → ℝ => F u x + ((dotProduct u uStar : ℝ) : EReal)) 0

/-- Weak duality bounds each adjoint zero-slice value by each primal zero-slice value. -/
theorem adjoint_zero_le_objectiveAtZero
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (x : Fin n → ℝ) (uStar : Fin m → ℝ) :
    adjointOfConvexBifunction F 0 uStar ≤ F.1 0 x :=
  (adjoint_zero_le_lagrangian F uStar x).trans (lagrangian_le_objectiveAtZero F.1 uStar x)

/-- If a primal zero-slice value is at most an adjoint zero-slice value, the two
values coincide by weak duality. -/
theorem objectiveAtZero_eq_adjoint_of_le
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (x : Fin n → ℝ) (uStar : Fin m → ℝ)
    (h : F.1 0 x ≤ adjointOfConvexBifunction F 0 uStar) :
    F.1 0 x = adjointOfConvexBifunction F 0 uStar :=
  le_antisymm h (adjoint_zero_le_objectiveAtZero F x uStar)

/-- Matching primal and adjoint zero-slice values certify a Lagrangian saddle point
with maximization in the multiplier and minimization in the decision. -/
theorem isSaddlePoint_of_objectiveAtZero_eq_adjoint
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F})
    (x : Fin n → ℝ) (uStar : Fin m → ℝ)
    (h : F.1 0 x = adjointOfConvexBifunction F 0 uStar) :
    IsSaddlePoint (lagrangian F.1) uStar x := by
  have hcenter : lagrangian F.1 uStar x = F.1 0 x :=
    le_antisymm (lagrangian_le_objectiveAtZero F.1 uStar x)
      (h.le.trans (adjoint_zero_le_lagrangian F uStar x))
  exact ⟨fun v => (lagrangian_le_objectiveAtZero F.1 v x).trans_eq hcenter.symm,
    fun y => (hcenter.trans h).le.trans (adjoint_zero_le_lagrangian F uStar y)⟩

/-- For a closed convex bifunction, normal primal and dual marginals and attainment at a
decision and multiplier imply that the pair is a Lagrangian saddle point and that its
primal zero-slice value is at most its adjoint zero-slice value. The latter inequality
alone forces equality by weak duality. -/
theorem normal_optimal_pair_saddle_and_zero_slice_comparison
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ClosedConvexBifunction F})
    (x : Fin n → ℝ) (uStar : Fin m → ℝ) :
    let p := convexProgramAssociatedWith F.1
    let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave ⟨F.1, F.2.1⟩)
    ((convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 ∧
        F.1 0 x = (⨅ y, F.1 0 y) ∧ adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 uStar = q 0) →
      IsSaddlePoint (lagrangian F.1) uStar x) ∧
    ((convexFunctionClosure p 0 = p 0 ∧ concaveClosure q 0 = q 0 ∧
        F.1 0 x = (⨅ y, F.1 0 y) ∧ adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 uStar = q 0) →
      F.1 0 x ≤ adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 uStar) ∧
    (F.1 0 x ≤ adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 uStar →
      F.1 0 x = adjointOfConvexBifunction ⟨F.1, F.2.1⟩ 0 uStar) := by
  let G : {G : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction G} := ⟨F.1, F.2.1⟩
  let p := convexProgramAssociatedWith F.1
  let q := concaveProgramAssociatedWith (adjointOfConvexBifunctionAsConcave G)
  have hmatch (hp : convexFunctionClosure p 0 = p 0)
      (hx : F.1 0 x = (⨅ y, F.1 0 y)) (hu : adjointOfConvexBifunction G 0 uStar = q 0) :
      F.1 0 x = adjointOfConvexBifunction G 0 uStar := by
    calc
      F.1 0 x = p 0 := by simpa only [p, convexProgramAssociatedWith, sInf_range] using hx
      _ = convexFunctionClosure p 0 := hp.symm
      _ = q 0 := (dualValueAtZero_eq_primalClosure G).symm
      _ = adjointOfConvexBifunction G 0 uStar := hu.symm
  refine ⟨?_, ?_, objectiveAtZero_eq_adjoint_of_le G x uStar⟩
  · rintro ⟨hp, _, hx, hu⟩
    exact isSaddlePoint_of_objectiveAtZero_eq_adjoint G x uStar (hmatch hp hx hu)
  · rintro ⟨hp, _, hx, hu⟩
    exact (hmatch hp hx hu).le

variable (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)

/-- For a closed proper jointly convex bifunction, maximizing the perturbation Lagrangian
over multipliers at a fixed decision recovers the objective at zero perturbation. -/
private theorem iSup_lagrangian_eq_objectiveAtZero
    (hF : is_convex_function (Function.uncurry F))
    (hclosed : LowerSemicontinuous (Function.uncurry F))
    (hproper : IsProperExtendedRealFunction (Function.uncurry F))
    (x : Fin n → ℝ) :
    (⨆ uStar, lagrangian F uStar x) = F 0 x := by
  let fx : (Fin m → ℝ) → EReal := fun u => F u x
  have hconv : ConvexFunction fx := by
    apply (convexFunctionOn_univ_iff_is_convex_function fx).2
    simpa [fx] using is_convex_function_precompose_linearMap_add hF
      (LinearMap.inl ℝ (Fin m → ℝ) (Fin n → ℝ)) (0, x)
  have hlsc : LowerSemicontinuous fx :=
    hclosed.comp (continuous_id.prodMk continuous_const)
  have hbiconj := fenchelConjugate_biconjugate_eq_of_closedConvex m fx hlsc hconv
    (fun u => hproper.ne_bot (u, x))
  have hlag (uStar : Fin m → ℝ) :
      lagrangian F uStar x = -ERealConvex.fenchelConjugate fx (-uStar) := by
    rw [ERealConvex.fenchelConjugate_eq_neg_iInf, neg_neg]
    simp [lagrangian_apply, fx, dotProduct_neg, sub_eq_add_neg]
  calc
    (⨆ uStar, lagrangian F uStar x) =
        ⨆ uStar, -ERealConvex.fenchelConjugate fx (-uStar) := iSup_congr hlag
    _ = ⨆ v, -ERealConvex.fenchelConjugate fx v := by
      apply le_antisymm
      · exact iSup_le fun uStar => le_iSup (fun v => -ERealConvex.fenchelConjugate fx v) (-uStar)
      · apply iSup_le
        intro v
        simpa only [neg_neg] using
          (le_iSup (fun uStar => -ERealConvex.fenchelConjugate fx (-uStar)) (-v))
    _ = ERealConvex.fenchelConjugate (ERealConvex.fenchelConjugate fx) 0 := by
      rw [fenchelConjugate_zero_eq_neg_iInf, ereal_iSup_neg_eq_neg_iInf]
    _ = F 0 x := congrFun hbiconj 0

/-- A finite minimizer of the zero section ensures that the marginal value at zero is finite. -/
private theorem marginal_zero_finite_of_optimalSolution {x : Fin n → ℝ}
    (hx : x ∈ ERealFunction.optimalSolutionSet (F 0)) :
    marginalValue F 0 ≠ ⊤ ∧ marginalValue F 0 ≠ ⊥ := by
  obtain ⟨hdom, heq, hbot⟩ := ERealFunction.mem_optimalSolutionSet_iff.mp hx
  change F 0 x = marginalValue F 0 at heq
  rw [← heq]
  exact ⟨(mem_effective_domain.mp hdom).ne, hbot⟩

/-- For a closed proper jointly convex bifunction, a supporting multiplier and a
finite minimizer of the zero section form a saddle point of the perturbation Lagrangian,
and every saddle point gives such a multiplier and minimizer. -/
theorem supportingMultiplier_and_optimal_iff_saddlePoint
    (hF : is_convex_function (Function.uncurry F))
    (hclosed : LowerSemicontinuous (Function.uncurry F))
    (hproper : IsProperExtendedRealFunction (Function.uncurry F))
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    (ERealFunction.IsSupportingMultiplier (marginalValue F) (dotProductEquiv ℝ (Fin m) uStar) ∧
      x ∈ ERealFunction.optimalSolutionSet (F 0)) ↔ IsSaddlePoint (lagrangian F) uStar x := by
  have htest (v : Fin m → ℝ) (y : Fin n → ℝ) (u : Fin m → ℝ) :
      lagrangian F v y ≤ F u y + ((dotProduct u v : ℝ) : EReal) :=
    iInf_le _ u
  have hzero (v : Fin m → ℝ) (y : Fin n → ℝ) : lagrangian F v y ≤ F 0 y := by
    simpa using htest v y 0
  constructor
  · rintro ⟨hm, hx⟩
    have heq : F 0 x = marginalValue F 0 := (ERealFunction.mem_optimalSolutionSet_iff.mp hx).2.1
    have hlower (y : Fin n → ℝ) : marginalValue F 0 ≤ lagrangian F uStar y := by
      apply le_iInf
      intro u
      have hbound : marginalValue F u ≤ F u y := sInf_le ⟨y, rfl⟩
      refine (hm.2.2 u).trans ?_
      simpa only [dotProductEquiv_apply_apply, dotProduct_comm uStar u] using
        (add_le_add_left hbound ((dotProduct u uStar : ℝ) : EReal))
    have hvalue : lagrangian F uStar x = marginalValue F 0 :=
      le_antisymm ((hzero uStar x).trans_eq heq) (hlower x)
    exact ⟨fun v => by rw [hvalue, ← heq]; exact hzero v x,
      fun y => hvalue.le.trans (hlower y)⟩
  · rintro ⟨hleft, hright⟩
    have hvalue : lagrangian F uStar x = F 0 x := by
      apply le_antisymm (hzero uStar x)
      rw [← iSup_lagrangian_eq_objectiveAtZero F hF hclosed hproper x]
      exact iSup_le hleft
    have heq : F 0 x = marginalValue F 0 := by
      refine le_antisymm (le_sInf ?_) (sInf_le ⟨x, rfl⟩)
      rintro _ ⟨y, rfl⟩
      exact hvalue.symm.le.trans ((hright y).trans (hzero uStar y))
    obtain ⟨⟨u₀, x₀⟩, hdom⟩ := hproper.effective_domain_nonempty
    have hfinite : F 0 x < ⊤ := by
      have hpair : F u₀ x₀ < ⊤ := mem_effective_domain.mp hdom
      have h := (hright x₀).trans (htest uStar x₀ u₀)
      rw [hvalue] at h
      exact h.trans_lt (by
        simpa using EReal.add_lt_add_right_coe hpair (dotProduct u₀ uStar))
    have hx : x ∈ ERealFunction.optimalSolutionSet (F 0) :=
      ERealFunction.mem_optimalSolutionSet_iff.mpr
        ⟨mem_effective_domain.mpr hfinite, heq, hproper.ne_bot (0, x)⟩
    have hfin := marginal_zero_finite_of_optimalSolution F hx
    refine ⟨⟨hfin.1, hfin.2, fun u => ?_⟩, hx⟩
    have hshift : marginalValue F u + ((dotProduct u uStar : ℝ) : EReal) =
        ⨅ y, F u y + ((dotProduct u uStar : ℝ) : EReal) := by
      simpa only [marginalValue, sInf_range] using iInf_add_real_eq (F u) (dotProduct u uStar)
    rw [← heq, ← hvalue, dotProductEquiv_apply_apply, dotProduct_comm uStar u, hshift]
    exact le_iInf fun y => (hright y).trans (htest uStar y u)

/-- For a closed proper jointly convex bifunction, a given decision is optimal at zero
exactly when it occurs in a saddle point of the perturbation Lagrangian, provided zero lies
in the relative or ordinary interior of the primal domain, or the graph is polyhedral
convex and zero lies in the primal domain. -/
theorem optimalSolution_iff_exists_lagrangian_saddlePoint
    (hF : is_convex_function (Function.uncurry F))
    (hclosed : LowerSemicontinuous (Function.uncurry F))
    (hproper : IsProperExtendedRealFunction (Function.uncurry F))
    (x : Fin n → ℝ)
    (hqualification :
      (0 : Fin m → ℝ) ∈ euclideanRelativeInterior_fin m (primalDom F) ∨
        (0 : Fin m → ℝ) ∈ interior (primalDom F) ∨
          (IsPolyhedralConvexFunction (m + n) (bifunctionGraphFunction F) ∧
            (0 : Fin m → ℝ) ∈ primalDom F)) :
    x ∈ ERealFunction.optimalSolutionSet (F 0) ↔
      ∃ uStar : Fin m → ℝ, IsSaddlePoint (lagrangian F) uStar x := by
  constructor
  · intro hx
    have hfin := marginal_zero_finite_of_optimalSolution F hx
    have hex : ∃ uStar, ERealFunction.IsSupportingMultiplier (marginalValue F)
        (dotProductEquiv ℝ (Fin m) uStar) := by
      rcases hqualification with hri | hint | ⟨hpoly, _⟩
      · exact (exists_multiplier_and_marginalDerivative_eq_neg_sInf F hF hfin (Or.inl hri)).1
      · exact (exists_multiplier_and_marginalDerivative_eq_neg_sInf F hF hfin (Or.inr hint)).1
      · exact exists_multiplier_of_polyhedralGraph F hpoly hfin
    obtain ⟨uStar, huStar⟩ := hex
    exact ⟨uStar, (supportingMultiplier_and_optimal_iff_saddlePoint F hF hclosed hproper uStar x).1
      ⟨huStar, hx⟩⟩
  · rintro ⟨uStar, hsaddle⟩
    exact ((supportingMultiplier_and_optimal_iff_saddlePoint F hF hclosed hproper uStar x).2
      hsaddle).2

end Bifunction
