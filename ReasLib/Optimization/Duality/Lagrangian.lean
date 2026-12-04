
/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Optimization.Constraints.FeasibleSet
public import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual

/-!
# Lagrangian duality for inequality constraints

The Lagrangian adds the pairing of the multiplier and the constraint vector
to the objective. Taking its extended-real infimum over the primal set
defines the dual objective. The module also treats the dual function extended
by `-∞` outside the nonnegative orthant.

A Lagrangian minimizer with vanishing constraints is primal optimal for a
nonnegative multiplier. An attained finite dual value supplies a subgradient
of the negated dual function through the negative constraint vector.
-/

noncomputable section

universe u

@[expose] public section

section

variable {E : Type u} {m : ℕ}
variable (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))

/-- The Lagrangian associated to an objective, an inequality-constraint map, and a multiplier
vector is the objective plus the finite-coordinate pairing with the constraints. -/
def lagrangian (multiplier : EuclideanSpace ℝ (Fin m)) : E → ℝ :=
  fun x ↦ f x + dotProduct multiplier (g x)

/-- The Lagrangian is the objective value plus the Euclidean pairing of the multiplier with the
constraint vector. -/
@[simp] theorem lagrangian_apply (multiplier : EuclideanSpace ℝ (Fin m)) (x : E) :
    lagrangian f g multiplier x = f x + dotProduct multiplier (g x) :=
  rfl

/-- The Lagrangian dual objective is the extended-real infimum of the Lagrangian over a set,
defined for every multiplier without a nonnegativity restriction. -/
def lagrangian_dual_objective (multiplier : EuclideanSpace ℝ (Fin m)) : EReal :=
  sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X)

/-- Evaluating the dual objective at a multiplier gives the infimum of the `EReal`-valued
Lagrangian over the set. -/
theorem lagrangian_dual_objective_eq_sInf
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    lagrangian_dual_objective X f g multiplier =
      sInf ((fun x : E ↦ (lagrangian f g multiplier x : EReal)) '' X) :=
  rfl

/-- The dual effective domain consists of the coordinatewise nonnegative multipliers in the
effective domain of the negated Lagrangian dual objective. -/
def lagrangian_dual_effective_domain : Set (EuclideanSpace ℝ (Fin m)) :=
  {multiplier | ∀ i : Fin m, 0 ≤ multiplier i} ∩
    effective_domain (fun μ ↦ -lagrangian_dual_objective X f g μ)

/-- A multiplier lies in the dual effective domain exactly when it is coordinatewise nonnegative
and the dual objective is greater than `-∞` there. -/
@[simp] theorem mem_lagrangian_dual_effective_domain
    (multiplier : EuclideanSpace ℝ (Fin m)) :
    multiplier ∈ lagrangian_dual_effective_domain X f g ↔
      (∀ i : Fin m, 0 ≤ multiplier i) ∧ ⊥ < lagrangian_dual_objective X f g multiplier := by
  simp [lagrangian_dual_effective_domain, effective_domain, lt_top_iff_ne_top,
    EReal.neg_eq_top_iff, bot_lt_iff_ne_bot]

end

section

open scoped BigOperators

variable {E : Type u}

/-- The Lagrangian of an objective and a finite family of inequality constraints with
nonnegative multipliers. -/
def dual_projected_subgradient_lagrangian {m : ℕ}
    (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) : E → ℝ :=
  lagrangian f (fun x ↦ WithLp.toLp 2 (fun i ↦ g i x))
    (WithLp.toLp 2 (fun i ↦ (lam i : ℝ)))

/-- Evaluating the Lagrangian gives the objective plus the sum of multiplier-weighted
constraint values. -/
@[simp] theorem dual_projected_subgradient_lagrangian_apply {m : ℕ}
    (f : E → ℝ) (g : Fin m → E → ℝ) (lam : Fin m → NNReal) (x : E) :
    dual_projected_subgradient_lagrangian f g lam x =
      f x + ∑ i, (lam i : ℝ) * g i x := by
  rfl

variable {m : ℕ}

/-- The Lagrangian value at a point with vanishing constraints equals the objective value
at that point. -/
lemma dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero
    {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E}
    (hzero : ∀ i : Fin m, g i xBar = 0) :
    dual_projected_subgradient_lagrangian f g lamBar xBar = f xBar := by
  -- The equality constraints make every penalty summand zero.
  rw [dual_projected_subgradient_lagrangian_apply]
  simp [hzero]

/-- Every feasible point has Lagrangian value at most its objective value, because the
multiplier vector is nonnegative and the constraint values are nonpositive. -/
lemma dual_projected_subgradient_lagrangian_le_objective_of_feasible
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {x : E}
    (hx : x ∈ dual_projected_subgradient_feasible_set X g) :
    dual_projected_subgradient_lagrangian f g lamBar x ≤ f x := by
  rcases (mem_dual_projected_subgradient_feasible_set.mp hx) with ⟨_, hxg⟩
  rw [dual_projected_subgradient_lagrangian_apply]
  -- Each penalty summand is nonpositive, so the whole penalty sum is nonpositive.
  have hsum_nonpos : ∑ i, (lamBar i : ℝ) * g i x ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (lamBar i)) (hxg i)
  linarith

/-- A point in the ambient set that minimizes the Lagrangian there for a nonnegative
multiplier vector and has vanishing constraints is feasible and minimizes the objective on
the inequality-constrained feasible set. -/
theorem primal_optimality_of_lagrangian_isMinOn_of_constraint_eq_zero
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {lamBar : Fin m → NNReal} {xBar : E}
    (hxBar : xBar ∈ X)
    (hmin : IsMinOn (dual_projected_subgradient_lagrangian f g lamBar) X xBar)
    (hzero : ∀ i : Fin m, g i xBar = 0) :
    xBar ∈ dual_projected_subgradient_feasible_set X g ∧
      IsMinOn f (dual_projected_subgradient_feasible_set X g) xBar := by
  refine ⟨constraint_eq_zero_mem_dual_projected_subgradient_feasible_set hxBar hzero, ?_⟩
  rw [isMinOn_iff]
  intro x hx
  rcases (mem_dual_projected_subgradient_feasible_set.mp hx) with ⟨hxX, hxg⟩
  have hlagMin : dual_projected_subgradient_lagrangian f g lamBar xBar ≤
      dual_projected_subgradient_lagrangian f g lamBar x :=
    (isMinOn_iff.mp hmin) x hxX
  -- Compare objective values through the Lagrangian at each feasible point.
  calc
    f xBar = dual_projected_subgradient_lagrangian f g lamBar xBar := by
      symm
      exact dual_projected_subgradient_lagrangian_eq_objective_of_constraint_eq_zero hzero
    _ ≤ dual_projected_subgradient_lagrangian f g lamBar x := hlagMin
    _ ≤ f x := dual_projected_subgradient_lagrangian_le_objective_of_feasible
      (X := X) (f := f) (g := g) (lamBar := lamBar) (x := x)
      (mem_dual_projected_subgradient_feasible_set.mpr ⟨hxX, hxg⟩)

end

section

open InnerProductSpace (toDualMap)
open Matrix

variable {E : Type u} {m : ℕ}

/-- The dual function is the Lagrangian dual objective on the coordinatewise nonnegative
orthant and is bottom elsewhere. The effective domain of its negative is contained in the
nonnegative orthant. -/
def dualFunction (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) : EReal :=
  if _ : ∀ i : Fin m, 0 ≤ lam i then
    lagrangian_dual_objective X f g lam
  else
    ⊥

/-- On the nonnegative orthant, the dual function is the extended-real infimum of the
Lagrangian values over the primal set. -/
theorem dualFunction_eq_sInf_of_nonneg
    (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m))
    (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    dualFunction X f g lam =
      sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X) := by
  simp [dualFunction, hlam, lagrangian_dual_objective, lagrangian]

/-- Outside the nonnegative orthant, the dual function is bottom. -/
@[simp] theorem dualFunction_eq_bot_of_not_nonneg
    (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m))
    (hlam : ¬ ∀ i : Fin m, 0 ≤ lam i) :
    dualFunction X f g lam = ⊥ := by
  simp [dualFunction, hlam]

/-- Every multiplier in the effective domain of the negative dual function is
coordinatewise nonnegative. -/
lemma mem_effective_domain_neg_dualFunction_imp_nonneg
    (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin m))
    (hmu : mu ∈ effective_domain (fun ν ↦ -dualFunction X f g ν)) :
    ∀ i : Fin m, 0 ≤ mu i := by
  intro i
  by_contra hi
  have hnot : ¬ ∀ j : Fin m, 0 ≤ mu j := by
    intro hnonneg
    exact hi (hnonneg i)
  have hdual_bot : dualFunction X f g mu = ⊥ :=
    dualFunction_eq_bot_of_not_nonneg X f g mu hnot

  have hnot_mem : mu ∉ effective_domain (fun ν ↦ -dualFunction X f g ν) := by
    simp [effective_domain, hdual_bot]
  exact hnot_mem hmu

/-- At a nonnegative multiplier, the dual function is bounded above by the Lagrangian
value at every point of the primal set. -/
lemma dualFunction_le_lagrangian_value_of_nonneg
    (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin m)) {x : E}
    (hx : x ∈ X) (hmu : ∀ i : Fin m, 0 ≤ mu i) :
    dualFunction X f g mu ≤ ((f x + dotProduct mu (g x) : ℝ) : EReal) := by
  rw [dualFunction_eq_sInf_of_nonneg X f g mu hmu]
  exact sInf_le ⟨x, hx, rfl⟩

/-- If a point of the primal set attains a finite dual value, its negative constraint
vector represents a continuous-dual subgradient of the negative dual function. -/
theorem mem_strongDualSubdifferential_neg_dualFunction
    (X : Set E) (f : E → ℝ) (g : E → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) (xLambda : E)
    (hxLambda : xLambda ∈ X)
    (hattained :
      dualFunction X f g lam =
        ((f xLambda + dotProduct lam (g xLambda) : ℝ) : EReal)) :
    toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (-(g xLambda)) ∈
      strongDualSubdifferential (fun μ ↦ -dualFunction X f g μ) lam := by
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨?_, ?_⟩
  · rw [effective_domain]
    refine
      (lt_top_iff_ne_top :
        -dualFunction X f g lam < (⊤ : EReal) ↔ -dualFunction X f g lam ≠ (⊤ : EReal)).2 ?_
    intro htop
    have hdual_bot : dualFunction X f g lam = ⊥ := by
      simpa using htop
    exact EReal.coe_ne_bot _ (hattained.symm.trans hdual_bot)
  · intro mu hmu
    have hMuNonneg : ∀ i : Fin m, 0 ≤ mu i :=
      mem_effective_domain_neg_dualFunction_imp_nonneg X f g mu hmu
    have hdual_le :
        dualFunction X f g mu ≤ ((f xLambda + dotProduct mu (g xLambda) : ℝ) : EReal) :=
      dualFunction_le_lagrangian_value_of_nonneg X f g mu hxLambda hMuNonneg
    have hpair :
        ((toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (-(g xLambda)) :
          Module.Dual ℝ (EuclideanSpace ℝ (Fin m))) (mu - lam) : ℝ) =
          -dotProduct (mu - lam) (g xLambda) := by
      have hbase :
          ((toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (g xLambda) :
            Module.Dual ℝ (EuclideanSpace ℝ (Fin m))) (mu - lam) : ℝ) =
            dotProduct (mu - lam) (g xLambda) := by
        simpa [InnerProductSpace.toDualMap_apply_apply, dotProduct, mul_comm] using
          (EuclideanSpace.inner_toLp_toLp (g xLambda).ofLp (mu - lam).ofLp)
      simpa [InnerProductSpace.toDualMap_apply_apply] using congrArg (fun z : ℝ ↦ -z) hbase
    have hneg :
        -((f xLambda + dotProduct mu (g xLambda) : ℝ) : EReal) ≤
          -dualFunction X f g mu := by
      exact (EReal.neg_le_neg_iff).2 hdual_le
    calc
      -dualFunction X f g mu
          ≥ -((f xLambda + dotProduct mu (g xLambda) : ℝ) : EReal) := hneg
      _ = -dualFunction X f g lam +
            (((toDualMap ℝ (EuclideanSpace ℝ (Fin m)) (-(g xLambda)) :
              Module.Dual ℝ (EuclideanSpace ℝ (Fin m))) (mu - lam) : ℝ) : EReal) := by
          rw [hattained, hpair]
          have hsub :
              dotProduct (mu - lam) (g xLambda) =
                dotProduct mu (g xLambda) - dotProduct lam (g xLambda) := by
            exact sub_dotProduct mu lam (g xLambda)
          have hreal :
              -(f xLambda + dotProduct mu (g xLambda)) =
                -(f xLambda + dotProduct lam (g xLambda)) +
                  (-dotProduct (mu - lam) (g xLambda)) := by
            linarith
          calc
            -((f xLambda + dotProduct mu (g xLambda) : ℝ) : EReal)
                = (((-(f xLambda + dotProduct mu (g xLambda)) : ℝ)) : EReal) := by
                    rw [EReal.coe_add,
                      EReal.neg_add
                        (Or.inl (EReal.coe_ne_bot _))
                        (Or.inl (EReal.coe_ne_top _))]
                    simp [sub_eq_add_neg, EReal.coe_add, add_comm]
            _ = (((-(f xLambda + dotProduct lam (g xLambda)) +
                    -dotProduct (mu - lam) (g xLambda) : ℝ)) : EReal) := by
                  exact congrArg (fun r : ℝ ↦ (r : EReal)) hreal
            _ = -((f xLambda + dotProduct lam (g xLambda) : ℝ) : EReal) +
                  (((-dotProduct (mu - lam) (g xLambda) : ℝ)) : EReal) := by
                    rw [EReal.coe_add, EReal.coe_add,
                      EReal.neg_add
                        (Or.inl (EReal.coe_ne_bot _))
                        (Or.inl (EReal.coe_ne_top _))]
                    simp [sub_eq_add_neg, add_comm, add_assoc]

end

@[expose] public section

noncomputable section

open Set Matrix
/- A nonpositive Lagrangian penalty on the primal feasible set gives weak duality. -/
theorem lagrangian_dual_objective_le_sInf_of_penalty_nonpos
    {E : Type*} {m : ℕ} {X F : Set E}
    {f : E → ℝ} {g : E → EuclideanSpace ℝ (Fin m)}
    (μ : EuclideanSpace ℝ (Fin m))
    (hFX : F ⊆ X)
    (hpenalty : ∀ y ∈ F, dotProduct μ (g y) ≤ 0) :
    lagrangian_dual_objective X f g μ ≤
      sInf ((fun y : E ↦ (f y : EReal)) '' F) := by
  apply le_sInf
  rintro z ⟨y, hy, rfl⟩
  apply le_trans (sInf_le ⟨y, hFX hy, rfl⟩ :
    lagrangian_dual_objective X f g μ ≤ (lagrangian f g μ y : EReal))
  apply EReal.coe_le_coe_iff.mpr
  rw [lagrangian_apply]
  exact add_le_of_nonpos_right (hpenalty y hy)

/- A Lagrangian minimizer with zero total penalty attains a finite dual value. -/
theorem lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero
    {E : Type*} {m : ℕ} {X : Set E}
    {f : E → ℝ} {g : E → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {x : E}
    (hx : x ∈ X)
    (hmin : IsMinOn (lagrangian f g μ) X x)
    (hcomp : dotProduct μ (g x) = 0) :
    lagrangian_dual_objective X f g μ = (f x : EReal) := by
  have hminE : IsMinOn (fun y ↦ (lagrangian f g μ y : EReal)) X x :=
    hmin.comp_mono EReal.coe_strictMono.monotone
  rw [lagrangian_dual_objective, sInf_image', hminE.iInf_eq hx,
    lagrangian_apply, hcomp, add_zero]

/- A Lagrangian minimizer with zero penalty maximizes the dual on any multiplier
set whose penalties at that same primal point are nonpositive. The multipliers
need not all be nonnegative; free equality multipliers are allowed. -/
theorem isMaxOn_lagrangian_dual_objective_of_isMinOn
    {E : Type*} {m : ℕ} {X : Set E}
    {f : E → ℝ} {g : E → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin m))} {μ : EuclideanSpace ℝ (Fin m)} {x : E}
    (hx : x ∈ X) (hmin : IsMinOn (lagrangian f g μ) X x)
    (hcomp : dotProduct μ (g x) = 0)
    (hpenalty : ∀ ν ∈ M, dotProduct ν (g x) ≤ 0) :
    IsMaxOn (lagrangian_dual_objective X f g) M μ := by
  have hvalue := lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero hx hmin hcomp
  intro ν hν
  rw [hvalue]
  have h := sInf_le (show (lagrangian f g ν x : EReal) ∈
    ((fun y : E => (lagrangian f g ν y : EReal)) '' X) from ⟨x,hx,rfl⟩)
  apply h.trans
  apply EReal.coe_le_coe_iff.mpr
  simpa only [lagrangian_apply] using add_le_of_nonpos_right (hpenalty ν hν)
