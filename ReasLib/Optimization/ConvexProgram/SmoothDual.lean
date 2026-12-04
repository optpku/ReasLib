module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

public import ReasLib.Analysis.Calculus.Gradient.Coordinate
public import ReasLib.Analysis.Convex.Optimality
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Basic

/-! # Dual feasibility for smooth inequality programs -/

@[expose] public section

open scoped BigOperators Pointwise

namespace SmoothInequalityDual

/-- The real-valued weighted objective `x ↦ f₀(x) + ∑ᵢ uᵢ* fᵢ(x)` for a finite family of
constraint functions and a multiplier vector `u*`. -/
noncomputable def weightedObjective {X ι : Type*} [Fintype ι]
    (f0 : X → ℝ) (f : ι → X → ℝ) (uStar : ι → ℝ) : X → ℝ :=
  fun x => f0 x + ∑ i, uStar i * f i x

/-- For a componentwise nonnegative multiplier, the dual objective is the infimum of the
weighted objective over the entire domain. It is `-∞` for any other multiplier. -/
noncomputable def dualObjective {X ι : Type*} [Fintype ι]
    (f0 : X → ℝ) (f : ι → X → ℝ) (uStar : ι → ℝ) : EReal :=
  open scoped Classical in
  if ∀ i, 0 ≤ uStar i then
    sInf (Set.range fun x => (weightedObjective f0 f uStar x : EReal))
  else
    ⊥

/-- A multiplier is dual-feasible when its dual objective value strictly exceeds `-∞`. -/
def DualFeasible {X ι : Type*} [Fintype ι]
    (f0 : X → ℝ) (f : ι → X → ℝ) (uStar : ι → ℝ) : Prop :=
  ⊥ < dualObjective f0 f uStar

/-- The explicit gradient sum `∇ f₀(x) + u₁* ∇ f₁(x) + ⋯ + u_m* ∇ f_m(x)` attached to a
multiplier `u*` in the differentiable ordinary convex program. -/
noncomputable def weightedGradient {m n : ℕ}
    (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  euclideanGradientAt f0 x + ∑ i : Fin m, (uStar i) • euclideanGradientAt (f i) x

/-- The objective and each constraint function are convex on the entire coordinate space. -/
def IsConvex {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f0 ∧ ∀ i, ConvexOn ℝ Set.univ (f i)

/-- A convex objective plus a nonnegative weighted sum of convex constraint functions
is convex on the whole coordinate space. -/
lemma convexOn_weightedObjective
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hsetup : IsConvex f0 f)
    (uStar : Fin m → ℝ) (hnonneg : ∀ i : Fin m, 0 ≤ uStar i) :
    ConvexOn ℝ (Set.univ : Set (Fin n → ℝ))
      (weightedObjective f0 f uStar) := by
  -- Each weighted constraint term stays convex because its coefficient is nonnegative.
  have hterm :
      ∀ i : Fin m,
        ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) (fun x => uStar i * f i x) := by
    intro i
    simpa [smul_eq_mul] using
      (ConvexOn.smul (c := uStar i) (hc := hnonneg i) (hsetup.2 i))
  -- Finite sums of convex terms remain convex.
  have hsum :
      ConvexOn ℝ (Set.univ : Set (Fin n → ℝ))
        (fun x => ∑ i : Fin m, uStar i * f i x) := by
    classical
    have hs :
        ∀ s : Finset (Fin m),
          ConvexOn ℝ (Set.univ : Set (Fin n → ℝ))
            (fun x => Finset.sum s (fun i => uStar i * f i x)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using
            (convexOn_const (s := (Set.univ : Set (Fin n → ℝ))) (c := (0 : ℝ)) convex_univ)
      | @insert i s hi hs =>
          simp only [Finset.sum_insert hi]
          exact ConvexOn.add (hterm i) hs
    simpa using hs Finset.univ
  -- Adding the convex objective term reconstructs the full weighted objective.
  exact ConvexOn.add hsetup.1 hsum

private theorem differentiable_weightedSum
    {m n : ℕ} (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (uStar : Fin m → ℝ) :
    Differentiable ℝ (fun y => ∑ i : Fin m, uStar i * f i y) := by
  refine Differentiable.fun_sum ?_
  intro i _
  simpa only [smul_eq_mul] using (hf_diff i).fun_const_smul (uStar i)

private theorem differentiable_weightedObjective
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (uStar : Fin m → ℝ) : Differentiable ℝ (weightedObjective f0 f uStar) := by
  exact hf0_diff.fun_add (differentiable_weightedSum f hf_diff uStar)

/-- The coordinate gradient of the weighted objective is the weighted sum of the coordinate
gradients of the differentiable objective and constraint functions. -/
theorem euclideanGradientAt_weightedObjective
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) :
    euclideanGradientAt (weightedObjective f0 f uStar) x =
      weightedGradient f0 f uStar x := by
  have hsumDiff := differentiable_weightedSum f hf_diff uStar
  have hsumFun :
      (fun y => ∑ j : Fin m, uStar j * f j y) =
        ∑ j : Fin m, (fun y => uStar j * f j y) := by
    funext y
    simp
  have hsumFDeriv :
      fderiv ℝ (fun y => ∑ j : Fin m, uStar j * f j y) x =
        ∑ j : Fin m, fderiv ℝ (fun y => uStar j * f j y) x := by
    rw [hsumFun]
    simpa using
      (fderiv_sum (u := Finset.univ) (A := fun j => fun y => uStar j * f j y) (x := x)
        (by
          intro j hj
          exact (hf_diff j).const_smul (uStar j) x))
  have hAddFDeriv :
      fderiv ℝ (weightedObjective f0 f uStar) x =
        fderiv ℝ f0 x + ∑ j : Fin m, fderiv ℝ (fun y => uStar j * f j y) x := by
    calc
      fderiv ℝ (weightedObjective f0 f uStar) x =
          fderiv ℝ f0 x + fderiv ℝ (fun y => ∑ j : Fin m, uStar j * f j y) x := by
            exact fderiv_fun_add (hf0_diff x) (hsumDiff x)
      _ = fderiv ℝ f0 x + ∑ j : Fin m, fderiv ℝ (fun y => uStar j * f j y) x := by
            rw [hsumFDeriv]
  have htermFDeriv :
      ∀ j : Fin m, fderiv ℝ (fun y => uStar j * f j y) x = uStar j • fderiv ℝ (f j) x := by
    intro j
    simpa [smul_eq_mul] using
      fderiv_fun_const_smul (x := x) (f := f j) (h := hf_diff j x) (c := uStar j)
  ext i
  have hEval :=
    congrArg
      (fun L : ((Fin n → ℝ) →L[ℝ] ℝ) => L (Pi.single i 1))
      hAddFDeriv
  simpa [weightedGradient, euclideanGradientAt,
    htermFDeriv, smul_eq_mul] using hEval

/-- With nonnegative multipliers and differentiable convex summands, the weighted gradient
vanishes exactly at global minimizers of the weighted objective. -/
theorem weightedGradient_eq_zero_iff_isMinOn
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hsetup : IsConvex f0 f)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ) (hnonneg : ∀ i, 0 ≤ uStar i) :
    weightedGradient f0 f uStar x = 0 ↔ IsMinOn (weightedObjective f0 f uStar) Set.univ x := by
  have hconv := convexOn_weightedObjective f0 f hsetup uStar hnonneg
  have hd := differentiable_weightedObjective f0 f hf0_diff hf_diff uStar x
  rw [hconv.isMinOn_univ_iff_fderiv_eq_zero hd,
    ← euclideanGradientAt_weightedObjective f0 f hf0_diff hf_diff uStar x]
  constructor
  · intro h
    ext y
    rw [fderiv_apply_eq_dot_euclideanGradientAt, h]
    simp
  · intro h
    ext i
    simp [euclideanGradientAt, h]

/-- For nonnegative multipliers, dual feasibility is equivalent to the weighted infimum
being strictly greater than `-∞`. -/
theorem dualFeasible_iff_of_nonneg {X ι : Type*} [Fintype ι]
    (f0 : X → ℝ) (f : ι → X → ℝ) (uStar : ι → ℝ) (hnonneg : ∀ i, 0 ≤ uStar i) :
    DualFeasible f0 f uStar ↔
      ⊥ < sInf (Set.range fun x => (weightedObjective f0 f uStar x : EReal)) := by
  simp [DualFeasible, dualObjective, hnonneg]

/-- For a nonnegative multiplier and differentiable convex summands, the dual objective
equals the weighted objective evaluated at any point with zero weighted gradient. -/
lemma dualObjective_eq_of_weightedGradient_eq_zero
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hsetup : IsConvex f0 f)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ)
    (hnonneg : ∀ i : Fin m, 0 ≤ uStar i)
    (hgradZero : weightedGradient f0 f uStar x = (0 : Fin n → ℝ)) :
    dualObjective f0 f uStar =
      ((weightedObjective f0 f uStar x : ℝ) : EReal) := by
  have hmin := (weightedGradient_eq_zero_iff_isMinOn
    f0 f hf0_diff hf_diff hsetup uStar x hnonneg).mp hgradZero
  rw [dualObjective, if_pos hnonneg]
  apply IsGLB.sInf_eq
  apply IsLeast.isGLB
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (hmin (Set.mem_univ y))

private theorem not_dualFeasible_of_not_nonneg
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (uStar : Fin m → ℝ) (hnotNonneg : ¬ ∀ i : Fin m, 0 ≤ uStar i) :
    ¬ DualFeasible f0 f uStar := by
  intro hfeasible
  -- The negative branch of the dual objective collapses to `-∞`.
  have hbotlt : (⊥ : EReal) < (⊥ : EReal) := by
    rw [DualFeasible,
      dualObjective, if_neg hnotNonneg] at hfeasible
    exact hfeasible
  exact lt_irrefl (⊥ : EReal) hbotlt

private theorem exists_stationary_of_dualFeasible
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hsetup : IsConvex f0 f)
    (hattained : ∀ uStar : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ uStar i) →
        (⊥ : EReal) <
          sInf (Set.range fun x : Fin n → ℝ =>
            ((weightedObjective f0 f uStar x : ℝ) : EReal)) →
          ∃ x : Fin n → ℝ,
            ∀ y : Fin n → ℝ,
              weightedObjective f0 f uStar x ≤
                weightedObjective f0 f uStar y)
    (uStar : Fin m → ℝ) (hnonneg : ∀ i : Fin m, 0 ≤ uStar i)
    (hfeasible : DualFeasible f0 f uStar) :
    ∃ x : Fin n → ℝ,
      weightedGradient f0 f uStar x = (0 : Fin n → ℝ) := by
  -- Feasibility rewrites to strict finiteness of the weighted-objective infimum.
  have hfiniteInf :
      (⊥ : EReal) <
        sInf (Set.range fun x : Fin n → ℝ =>
          ((weightedObjective f0 f uStar x : ℝ) : EReal)) :=
    (dualFeasible_iff_of_nonneg
      f0 f uStar hnonneg).1 hfeasible
  -- The standing attainment hypothesis then supplies a minimizer.
  rcases hattained uStar hnonneg hfiniteInf with ⟨x, hxLower⟩
  refine ⟨x, ?_⟩
  -- A minimizer of the differentiable convex weighted objective has zero weighted gradient.
  exact
    (weightedGradient_eq_zero_iff_isMinOn
      f0 f hf0_diff hf_diff hsetup uStar x hnonneg).2 (isMinOn_univ_iff.mpr hxLower)

private theorem dualFeasible_of_stationary
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hsetup : IsConvex f0 f)
    (uStar : Fin m → ℝ) (x : Fin n → ℝ)
    (hnonneg : ∀ i : Fin m, 0 ≤ uStar i)
    (hgradZero : weightedGradient f0 f uStar x = (0 : Fin n → ℝ)) :
    DualFeasible f0 f uStar := by
  have hdualEq :
      dualObjective f0 f uStar =
        ((weightedObjective f0 f uStar x : ℝ) : EReal) :=
    dualObjective_eq_of_weightedGradient_eq_zero
      f0 f hf0_diff hf_diff hsetup uStar x hnonneg hgradZero
  -- The dual objective equals an attained real value, hence lies strictly above `-∞`.
  rw [DualFeasible, hdualEq]
  simp

/-- Assume the objective and all constraints are differentiable and convex on the entire coordinate
space, and every nonnegative weighted objective with infimum above `-∞` attains its minimum.
A multiplier is dual-feasible exactly when it is nonnegative and the weighted gradient vanishes
somewhere. At every stationary point for a nonnegative multiplier, the dual objective equals
the attained weighted value. -/
theorem dualFeasible_iff_nonneg_and_exists_stationary
    {m n : ℕ} (f0 : (Fin n → ℝ) → ℝ) (f : Fin m → (Fin n → ℝ) → ℝ)
    (hf0_diff : Differentiable ℝ f0)
    (hf_diff : ∀ i : Fin m, Differentiable ℝ (f i))
    (hsetup : IsConvex f0 f)
    (hattained : ∀ uStar : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ uStar i) →
        (⊥ : EReal) <
          sInf (Set.range fun x : Fin n → ℝ =>
            ((weightedObjective f0 f uStar x : ℝ) : EReal)) →
          ∃ x : Fin n → ℝ,
            ∀ y : Fin n → ℝ,
              weightedObjective f0 f uStar x ≤
                weightedObjective f0 f uStar y) :
    (∀ uStar : Fin m → ℝ,
      DualFeasible f0 f uStar ↔
        (∀ i : Fin m, 0 ≤ uStar i) ∧
          ∃ x : Fin n → ℝ,
            weightedGradient f0 f uStar x = (0 : Fin n → ℝ)) ∧
    (∀ uStar : Fin m → ℝ, ∀ x : Fin n → ℝ,
      (∀ i : Fin m, 0 ≤ uStar i) →
      weightedGradient f0 f uStar x = (0 : Fin n → ℝ) →
      dualObjective f0 f uStar =
        ((weightedObjective f0 f uStar x : ℝ) : EReal)) := by
  refine ⟨?_, ?_⟩
  · intro uStar
    constructor
    · intro hfeasible
      by_cases hnonneg : ∀ i : Fin m, 0 ≤ uStar i
      · -- On the nonnegative branch, feasibility yields a minimizer and hence a zero gradient.
        rcases
            exists_stationary_of_dualFeasible
              f0 f hf0_diff hf_diff hsetup hattained uStar hnonneg hfeasible with
          ⟨x, hgradZero⟩
        refine ⟨hnonneg, x, ?_⟩
        exact hgradZero
      · -- On the complementary branch, dual feasibility is impossible because the dual objective
        -- is definitionally `-∞`.
        exact False.elim
          ((not_dualFeasible_of_not_nonneg
            f0 f uStar hnonneg) hfeasible)
    · rintro ⟨hnonneg, x, hgradZero⟩
      -- The reverse implication is the same attained-value argument packaged as a helper.
      exact
        dualFeasible_of_stationary
          f0 f hf0_diff hf_diff hsetup uStar x hnonneg hgradZero
  · intro uStar x hnonneg hgradZero
    exact
      dualObjective_eq_of_weightedGradient_eq_zero
        f0 f hf0_diff hf_diff hsetup uStar x hnonneg hgradZero

end SmoothInequalityDual
