/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen, Siyuan Shao, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Tactic.Ring
import ReasLib.Data.EReal.Supremum
public import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Data.EReal.RealBounds
import ReasLib.LinearAlgebra.Matrix.Dual
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fenchel conjugation under affine changes

An affine change of primal variables transports the dual argument by the inverse
dual map and adds a real correction. The coordinate formulas cover translations,
linear tilts, constants, and normalization by the value at a base point. The
conjugate of a real affine function is a shifted indicator of the singleton
containing its slope.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 12, 13, 21, and 23.
-/

@[expose] public section

universe u v

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

/-- The Fenchel integrand of an affine precomposition and affine perturbation equals the
integrand at the inverse dual transport plus the finite correction `y a - c - b a`. -/
private lemma affineChangeIntegrand_eq_core_addConstant
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) (x : V) :
    (y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      (((A.dualMap.symm (y - b)) (A (x - a)) : ℝ) : EReal) - f (A (x - a)) +
        ((y a - c - b a : ℝ) : EReal) := by
  let z : E := A (x - a)
  have hPairing :
      (A.dualMap.symm (y - b)) z + (y a - c - b a) = y x - b x - c := by
    -- Evaluate the inverse-transpose term on `z = A (x - a)` and simplify the real arithmetic.
    calc
      (A.dualMap.symm (y - b)) z + (y a - c - b a)
          = ((y - b) (x - a)) + (y a - c - b a) := by
              rw [LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply]
              simp [z]
      _ = (y (x - a) - b (x - a)) + (y a - c - b a) := by
            rfl
      _ = ((y x - y a) - (b x - b a)) + (y a - c - b a) := by
            rw [show y (x - a) = y x - y a by simp]
            rw [show b (x - a) = b x - b a by simp]
      _ = y x - b x - c := by
            ring
  have hCast :
      (((A.dualMap.symm (y - b)) z : ℝ) : EReal) + ((y a - c - b a : ℝ) : EReal) =
        ((y x - b x - c : ℝ) : EReal) := by
    -- Package the real identity into a single `EReal` cast.
    rw [← EReal.coe_add]
    exact congrArg (fun t : ℝ ↦ (t : EReal)) hPairing
  -- Isolate the only non-finite term `f z`, then use the casted real identity above.
  calc
    (y x : EReal) - (f z + (b x : EReal) + (c : EReal))
        = (((y x - b x - c : ℝ) : EReal)) - f z := by
            calc
              (y x : EReal) - (f z + (b x : EReal) + (c : EReal))
                  = (y x : EReal) - (f z + ((b x + c : ℝ) : EReal)) := by
                      rw [add_assoc, ← EReal.coe_add]
              _ = ((y x : EReal) - ((b x + c : ℝ) : EReal)) - f z := by
                    have hneg :
                        -(f z + ((b x + c : ℝ) : EReal)) =
                          -f z - ((b x + c : ℝ) : EReal) := by
                      rw [EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))]
                    rw [sub_eq_add_neg, hneg]
                    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
                    simp [add_assoc, add_comm]
              _ = (((y x - b x - c : ℝ) : EReal)) - f z := by
                    rw [← EReal.coe_sub]
                    congr 1
                    ring
    _ = (((A.dualMap.symm (y - b)) z : ℝ) : EReal) - f z + ((y a - c - b a : ℝ) : EReal) := by
          calc
            (((y x - b x - c : ℝ) : EReal)) - f z
                = ((((A.dualMap.symm (y - b)) z : ℝ) : EReal) +
                    ((y a - c - b a : ℝ) : EReal)) - f z := by
                      rw [hCast]
            _ = (((A.dualMap.symm (y - b)) z : ℝ) : EReal) - f z +
                  ((y a - c - b a : ℝ) : EReal) := by
                    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The Fenchel conjugate of an affine precomposition and affine perturbation is the conjugate
at the inverse dual transport, shifted by `y a - c - b a`. -/
theorem conjugate_function_affine_change_of_variables
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) =
      fun y ↦
        conjugate_function f (A.dualMap.symm (y - b)) +
          ((y a - c - b a : ℝ) : EReal) := by
  funext y
  let K : ℝ := y a - c - b a
  let core : E → EReal := fun z ↦ ((A.dualMap.symm (y - b) z : ℝ) : EReal) - f z
  -- Expand both conjugates into indexed suprema so the substitution acts on the index.
  rw [conjugate_function_apply, conjugate_function_apply, sSup_range, sSup_range]
  have hIntegrand :
      (fun x : V ↦ (y x : EReal) - (f (A (x - a)) + (b x : EReal) + (c : EReal))) =
        fun x : V ↦ core (A (x - a)) + (K : EReal) := by
    -- Normalize each integrand to the change-of-variables core plus the affine constant.
    funext x
    simpa [core, K] using affineChangeIntegrand_eq_core_addConstant f A a b y c x
  -- Transport the supremum along `x ↦ A (x - a)` and then extract the constant `K`.
  rw [hIntegrand]
  rw [show (⨆ x : V, core (A (x - a)) + (K : EReal)) =
      ⨆ z : E, core z + (K : EReal) from
    Equiv.iSup_comp (g := fun z ↦ core z + (K : EReal))
      ((Equiv.subRight a).trans A.toEquiv)]
  rw [iSup_addRightEReal K core]

/-- Evaluating the Fenchel conjugate of an affine precomposition and affine perturbation at a
dual vector gives the conjugate at the inverse dual transport plus `y a - c - b a`. -/
@[simp] theorem conjugate_function_affine_change_of_variables_apply
    (f : E → EReal) (A : V ≃ₗ[ℝ] E) (a : V) (b y : Module.Dual ℝ V) (c : ℝ) :
    conjugate_function (fun x : V ↦ f (A (x - a)) + (b x : EReal) + (c : EReal)) y =
      conjugate_function f (A.dualMap.symm (y - b)) +
        ((y a - c - b a : ℝ) : EReal) := by
  simpa using congrArg (fun g : Module.Dual ℝ V → EReal ↦ g y)
    (conjugate_function_affine_change_of_variables f A a b c)

open scoped Matrix

/-- Rewriting a dot product after applying the inverse linear equivalence, using the assumed
adjoint relation. -/
private lemma dotProduct_linearEquiv_symm_eq (n : Nat) (A AStar : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real))
    (hAStar : ∀ x y : Fin n → Real, (A x) ⬝ᵥ y = x ⬝ᵥ AStar y) (y v : Fin n → Real) :
    (A.symm y) ⬝ᵥ v = y ⬝ᵥ AStar.symm v := by
  -- Apply the adjoint identity to `x = A⁻¹ y` and `y = (A*)⁻¹ v`, then simplify.
  simpa using (hAStar (A.symm y) (AStar.symm v)).symm

/-- For an extended-real function `h` and a linear equivalence `A` with adjoint
`AStar`, let `f(x) = h(A(x - a)) + ⟪x,aStar⟫ + α`. Its Fenchel conjugate at
`xStar` is the conjugate of `h` at `AStar.symm (xStar - aStar)`, shifted by
`⟪xStar,a⟫ - α - ⟪a,aStar⟫`. -/
theorem fenchelConjugate_affineTransform (n : Nat) (h : (Fin n → Real) → EReal)
    (A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real))
    (AStar : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real))
    (hAStar : ∀ x y : Fin n → Real, (A x) ⬝ᵥ y = x ⬝ᵥ AStar y) (a aStar : Fin n → Real)
    (α : Real) :
    let f : (Fin n → Real) → EReal :=
      fun x => h (A (x - a)) + ((x ⬝ᵥ aStar : Real) : EReal) + (α : EReal)
    let αStar : Real := -α - (a ⬝ᵥ aStar)
    ERealConvex.fenchelConjugate f =
      fun xStar =>
        ERealConvex.fenchelConjugate h (AStar.symm (xStar - aStar)) + ((xStar ⬝ᵥ a : Real) : EReal) +
          (αStar : EReal) := by
  dsimp only
  funext xStar
  let D := dotProductEquiv ℝ (Fin n)
  have hD (v x : Fin n → ℝ) : D v x = x ⬝ᵥ v := dotProduct_comm v x
  have hDual : A.dualMap.symm (D xStar - D aStar) = D (AStar.symm (xStar - aStar)) := by
    rw [← map_sub, LinearEquiv.dualMap_symm]
    apply LinearMap.ext
    intro y
    rw [LinearEquiv.dualMap_apply, hD, hD]
    exact dotProduct_linearEquiv_symm_eq n A AStar hAStar y (xStar - aStar)
  have hPrimal :
      (fun x : Fin n → ℝ => h (A (x - a)) + ((x ⬝ᵥ aStar : ℝ) : EReal) + (α : EReal)) =
      (fun x : Fin n → ℝ => h (A (x - a)) + (D aStar x : EReal) + (α : EReal)) := by
    funext x
    rw [hD]
  rw [hPrimal, ERealConvex.fenchelConjugate_eq_conjugate_function,
    ERealConvex.fenchelConjugate_eq_conjugate_function,
    conjugate_function_affine_change_of_variables_apply, hDual, hD, hD, add_assoc, ← EReal.coe_add]
  have hshift : a ⬝ᵥ xStar - α - a ⬝ᵥ aStar = xStar ⬝ᵥ a + (-α - a ⬝ᵥ aStar) := by
    rw [dotProduct_comm a xStar]
    ring
  rw [hshift]

/-- The translated difference function `y ↦ f (x + y) - f x` associated to `f` at `x`. -/
noncomputable def translatedDifferenceFunctionAt {X : Type*} [Add X]
    (f : X → EReal) (x : X) : X → EReal :=
  fun y => f (x + y) - f x

namespace ERealConvex

/-- A finite real upper bound on the conjugate after affine transport is equivalent
to the bound shifted by `α - ⟪a,xStar - aStar⟫` at the inverse adjoint argument. -/
lemma fenchelConjugate_affineTransform_le_coe_iff (n : Nat) (h : (Fin n → Real) → EReal)
    (A AStar : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real))
    (hAStar : ∀ x y : Fin n → Real, (A x) ⬝ᵥ y = x ⬝ᵥ AStar y) (a aStar : Fin n → Real)
    (α : Real) (xStar : Fin n → Real) (μ : Real) :
    let f : (Fin n → Real) → EReal :=
      fun x => h (A (x - a)) + ((x ⬝ᵥ aStar : Real) : EReal) + (α : EReal)
    let b' : Fin n → Real := AStar.symm (xStar - aStar)
    let μ' : Real := μ + α - (a ⬝ᵥ (xStar - aStar))
    ERealConvex.fenchelConjugate f xStar ≤ (μ : EReal) ↔ ERealConvex.fenchelConjugate h b' ≤ (μ' : EReal) := by
  dsimp only
  rw [fenchelConjugate_affineTransform n h A AStar hAStar a aStar α]
  dsimp only
  rw [add_assoc, ← EReal.coe_add]
  let c : ℝ := xStar ⬝ᵥ a + (-α - a ⬝ᵥ aStar)
  have hc : μ - c = μ + α - a ⬝ᵥ (xStar - aStar) := by
    dsimp [c]
    rw [dotProduct_sub, dotProduct_comm xStar a]
    ring
  change fenchelConjugate h (AStar.symm (xStar - aStar)) + (c : EReal) ≤ (μ : EReal) ↔ _
  rw [← hc, EReal.coe_sub]
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c))
    (Or.inl (EReal.coe_ne_top c))).symm

/-- An affine minorant of the transformed function is equivalent to an affine
minorant of the original function with inverse adjoint slope and shifted intercept. -/
lemma affineMinorant_affineTransform_iff (n : Nat) (h : (Fin n → Real) → EReal)
    (A AStar : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real))
    (hAStar : ∀ x y : Fin n → Real, (A x) ⬝ᵥ y = x ⬝ᵥ AStar y) (a aStar : Fin n → Real)
    (α : Real) (xStar : Fin n → Real) (μ : Real) :
    let b' : Fin n → Real := AStar.symm (xStar - aStar)
    let μ' : Real := μ + α - (a ⬝ᵥ (xStar - aStar))
    (∀ x : Fin n → Real,
          ((x ⬝ᵥ xStar - μ : Real) : EReal) ≤
            h (A (x - a)) + ((x ⬝ᵥ aStar : Real) : EReal) + (α : EReal)) ↔
      (∀ y : Fin n → Real, ((y ⬝ᵥ b' - μ' : Real) : EReal) ≤ h y) := by
  dsimp only
  rw [← fenchelConjugate_le_coe_iff_affine_le n _ xStar μ,
    ← fenchelConjugate_le_coe_iff_affine_le n h]
  exact fenchelConjugate_affineTransform_le_coe_iff n h A AStar hAStar a aStar α xStar μ

open scoped Pointwise

/-- Subtracting the linear form `x ↦ ⟪x, xStar⟫` from `f` translates
the argument of its Fenchel conjugate by `+xStar`. -/
lemma fenchelConjugate_sub_dotProduct {n : Nat}
    (f : (Fin n → Real) → EReal) (xStar : Fin n → Real) :
    let g : (Fin n → Real) → EReal := fun x => f x - ((dotProduct x xStar : Real) : EReal)
    fenchelConjugate g = fun yStar => fenchelConjugate f (yStar + xStar) := by
  classical
  -- Apply `fenchelConjugate_affineTransform` with `A = id`, `a = 0`, `aStar = -xStar`, `α = 0`.
  have h :=
    (fenchelConjugate_affineTransform (n := n) (h := f)
      (A := LinearEquiv.refl ℝ (Fin n → Real))
      (AStar := LinearEquiv.refl ℝ (Fin n → Real))
      (hAStar := by intro x y; simp)
      (a := 0) (aStar := -xStar) (α := 0)
    )
  -- Unfold the `let` and simplify.
  simpa [sub_eq_add_neg, dotProduct_neg, add_assoc, add_left_comm, add_comm] using h

/-- Subtracting the linear form `x ↦ ⟪x, xStar⟫` translates the effective
domain of the Fenchel conjugate by `-xStar`. -/
theorem conjugateDomain_sub_dotProduct {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (xStar : Fin n → ℝ) :
    effective_domain (fenchelConjugate (fun x => f x - ((dotProduct x xStar : ℝ) : EReal))) =
      effective_domain (fenchelConjugate f) - ({xStar} : Set (Fin n → ℝ)) := by
  rw [fenchelConjugate_sub_dotProduct, Set.sub_singleton]
  ext y
  constructor
  · intro hy
    exact ⟨y + xStar, hy, add_sub_cancel_right y xStar⟩
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_effective_domain, sub_add_cancel] using hz

open scoped Matrix Pointwise

/-- Translating the primal argument by `a` translates the range of affine differences
by the pairing of `a` with the dual direction. -/
private lemma range_conjugate_translate {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (a xStar : Fin n → ℝ) :
    Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - h (x - a)) =
      (fun z : EReal => z + ((dotProduct a xStar : ℝ) : EReal)) ''
        Set.range (fun y => ((y ⬝ᵥ xStar : ℝ) : EReal) - h y) := by
  classical
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(((x - a) ⬝ᵥ xStar : ℝ) : EReal) - h (x - a), ?_⟩
    refine ⟨⟨x - a, rfl⟩, ?_⟩
    have hdot :
        (x ⬝ᵥ xStar : ℝ) = (x - a) ⬝ᵥ xStar + dotProduct a xStar := by
      calc
        x ⬝ᵥ xStar = ((x - a) + a) ⬝ᵥ xStar := by
          simp
        _ = (x - a) ⬝ᵥ xStar + a ⬝ᵥ xStar := by
          simp
        _ = (x - a) ⬝ᵥ xStar + dotProduct a xStar := by rfl
    have hdot' :
        ((x ⬝ᵥ xStar : ℝ) : EReal) =
          ((x - a) ⬝ᵥ xStar : ℝ) + ((dotProduct a xStar : ℝ) : EReal) := by
      calc
        ((x ⬝ᵥ xStar : ℝ) : EReal) =
            (((x - a) ⬝ᵥ xStar + dotProduct a xStar : ℝ) : EReal) := by
          rw [hdot]
        _ = ((x - a) ⬝ᵥ xStar : ℝ) + ((dotProduct a xStar : ℝ) : EReal) := by
          simpa using (EReal.coe_add ((x - a) ⬝ᵥ xStar) (dotProduct a xStar))
    calc
      (((x - a) ⬝ᵥ xStar : ℝ) : EReal) - h (x - a) + ((dotProduct a xStar : ℝ) : EReal) =
          ((((x - a) ⬝ᵥ xStar : ℝ) : EReal) + ((dotProduct a xStar : ℝ) : EReal)) -
            h (x - a) := by
        simp [sub_eq_add_neg, add_assoc, add_comm]
      _ = ((x ⬝ᵥ xStar : ℝ) : EReal) - h (x - a) := by
        rw [hdot'.symm]
  · rintro ⟨z, ⟨y, rfl⟩, rfl⟩
    refine ⟨y + a, ?_⟩
    have hdot :
        (y + a) ⬝ᵥ xStar = y ⬝ᵥ xStar + dotProduct a xStar := by
      simp
    calc
      (((y + a) ⬝ᵥ xStar : ℝ) : EReal) - h ((y + a) - a) =
          (((y + a) ⬝ᵥ xStar : ℝ) : EReal) - h y := by
        simp [sub_eq_add_neg, add_assoc, add_comm]
      _ =
          (((y ⬝ᵥ xStar : ℝ) : EReal) + ((dotProduct a xStar : ℝ) : EReal)) - h y := by
        simp [hdot, EReal.coe_add]
      _ = ((y ⬝ᵥ xStar : ℝ) : EReal) - h y + ((dotProduct a xStar : ℝ) : EReal) := by
        simp [sub_eq_add_neg, add_left_comm, add_comm]

/-- Precomposing `h` by `x ↦ x - a` adds the pairing with `a` to its Fenchel conjugate. -/
lemma fenchelConjugate_translate {n : ℕ} (h : (Fin n → ℝ) → EReal) (a : Fin n → ℝ) :
    fenchelConjugate (fun x => h (x - a)) =
      fun xStar => fenchelConjugate h xStar + ((dotProduct a xStar : ℝ) : EReal) := by
  classical
  funext xStar
  have hrange :=
    range_conjugate_translate (h := h) (a := a) (xStar := xStar)
  simpa only [fenchelConjugate_apply, Set.range, eq_comm] using
    calc
      sSup (Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - h (x - a))) =
          sSup ((fun z : EReal => z + ((dotProduct a xStar : ℝ) : EReal)) ''
            Set.range (fun y => ((y ⬝ᵥ xStar : ℝ) : EReal) - h y)) := by
        simp [hrange]
      _ =
          sSup (Set.range (fun y => ((y ⬝ᵥ xStar : ℝ) : EReal) - h y)) +
            ((dotProduct a xStar : ℝ) : EReal) := by
        rw [← Set.image2_singleton_right, EReal.sSup_image2_add, sSup_singleton]

/-- Adding a linear functional to `h` subtracts its coefficients from the dual direction
in each affine difference. -/
private lemma affine_piece_add_linear {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (aStar : Fin n → ℝ) (x xStar : Fin n → ℝ) :
    ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + ((dotProduct x aStar : ℝ) : EReal)) =
      ((x ⬝ᵥ (xStar - aStar) : ℝ) : EReal) - h x := by
  have hneg :
      -(h x + ((dotProduct x aStar : ℝ) : EReal)) =
        -h x - ((dotProduct x aStar : ℝ) : EReal) := by
    exact
      (EReal.neg_add (x := h x) (y := ((dotProduct x aStar : ℝ) : EReal))
        (Or.inr (by simp)) (Or.inr (by simp)))
  have hdotE :
      ((x ⬝ᵥ (xStar - aStar) : ℝ) : EReal) =
        ((x ⬝ᵥ xStar : ℝ) : EReal) - ((dotProduct x aStar : ℝ) : EReal) := by
    have hdot :
        ((x ⬝ᵥ (xStar - aStar) : ℝ) : EReal) =
          ((x ⬝ᵥ xStar - x ⬝ᵥ aStar : ℝ) : EReal) := by
      exact congrArg (fun r : ℝ => (r : EReal)) (dotProduct_sub x xStar aStar)
    calc
      ((x ⬝ᵥ (xStar - aStar) : ℝ) : EReal) =
          ((x ⬝ᵥ xStar - x ⬝ᵥ aStar : ℝ) : EReal) := hdot
      _ = ((x ⬝ᵥ xStar : ℝ) : EReal) - ((dotProduct x aStar : ℝ) : EReal) := by
        simp [EReal.coe_sub]
  calc
    ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + ((dotProduct x aStar : ℝ) : EReal)) =
        ((x ⬝ᵥ xStar : ℝ) : EReal) + -(h x + ((dotProduct x aStar : ℝ) : EReal)) := by
      simp [sub_eq_add_neg]
    _ = ((x ⬝ᵥ xStar : ℝ) : EReal) + (-h x - ((dotProduct x aStar : ℝ) : EReal)) := by
      simp [hneg]
    _ = ((x ⬝ᵥ xStar : ℝ) : EReal) - ((dotProduct x aStar : ℝ) : EReal) - h x := by
      simp [sub_eq_add_neg, add_assoc, add_comm]
    _ = ((x ⬝ᵥ (xStar - aStar) : ℝ) : EReal) - h x := by
      rw [hdotE.symm]

/-- Adding a linear functional translates the dual direction in the range of affine differences. -/
private lemma range_conjugate_add_linear {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (aStar xStar : Fin n → ℝ) :
    Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + ((dotProduct x aStar : ℝ) : EReal))) =
      Set.range (fun x => ((x ⬝ᵥ (xStar - aStar) : ℝ) : EReal) - h x) := by
  classical
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simpa using
      (affine_piece_add_linear (h := h) (aStar := aStar) (x := x) (xStar := xStar)).symm
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simpa using
      (affine_piece_add_linear (h := h) (aStar := aStar) (x := x) (xStar := xStar))

/-- Adding the linear functional with coefficients `aStar` to `h` evaluates its Fenchel
conjugate at `xStar - aStar`. -/
lemma fenchelConjugate_add_linear {n : ℕ} (h : (Fin n → ℝ) → EReal) (aStar : Fin n → ℝ) :
    fenchelConjugate (fun x => h x + ((dotProduct x aStar : ℝ) : EReal)) =
      fun xStar => fenchelConjugate h (xStar - aStar) := by
  classical
  funext xStar
  have hrange :=
    range_conjugate_add_linear (h := h) (aStar := aStar) (xStar := xStar)
  simpa only [fenchelConjugate_apply, Set.range, eq_comm] using congrArg sSup hrange

/-- Adding the real constant `α` subtracts `α` from each affine difference. -/
private lemma affine_piece_add_const {n : ℕ} (h : (Fin n → ℝ) → EReal) (α : ℝ)
    (x xStar : Fin n → ℝ) :
    ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + (α : EReal)) =
      (((x ⬝ᵥ xStar : ℝ) : EReal) - h x) + ((-α : ℝ) : EReal) := by
  have hneg :
      -(h x + (α : EReal)) =
        -h x - (α : EReal) := by
    exact
      (EReal.neg_add (x := h x) (y := (α : EReal))
        (Or.inr (by simp)) (Or.inr (by simp)))
  calc
    ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + (α : EReal)) =
        ((x ⬝ᵥ xStar : ℝ) : EReal) + -(h x + (α : EReal)) := by
      simp [sub_eq_add_neg]
    _ = ((x ⬝ᵥ xStar : ℝ) : EReal) + (-h x - (α : EReal)) := by
      simp [hneg]
    _ = (((x ⬝ᵥ xStar : ℝ) : EReal) - h x) + ((-α : ℝ) : EReal) := by
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Adding the real constant `α` shifts the range of affine differences by `-α`. -/
private lemma range_conjugate_add_const {n : ℕ} (h : (Fin n → ℝ) → EReal) (α : ℝ)
    (xStar : Fin n → ℝ) :
    Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + (α : EReal))) =
      (fun z : EReal => z + ((-α : ℝ) : EReal)) ''
        Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - h x) := by
  classical
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨((x ⬝ᵥ xStar : ℝ) : EReal) - h x, ?_⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    simpa using
      (affine_piece_add_const (h := h) (α := α) (x := x) (xStar := xStar)).symm
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simpa using
      (affine_piece_add_const (h := h) (α := α) (x := x) (xStar := xStar))

/-- Adding the real constant `α` to `h` subtracts `α` from its Fenchel conjugate. -/
lemma fenchelConjugate_add_const {n : ℕ} (h : (Fin n → ℝ) → EReal) (α : ℝ) :
    fenchelConjugate (fun x => h x + (α : EReal)) =
      fun xStar => fenchelConjugate h xStar - (α : EReal) := by
  classical
  funext xStar
  have hrange :=
    range_conjugate_add_const (h := h) (α := α) (xStar := xStar)
  simpa only [fenchelConjugate_apply, Set.range, eq_comm] using
    calc
      sSup (Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - (h x + (α : EReal)))) =
          sSup ((fun z : EReal => z + ((-α : ℝ) : EReal)) ''
            Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - h x)) := by
        simp [hrange]
      _ =
          sSup (Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - h x)) +
            ((-α : ℝ) : EReal) := by
        rw [← Set.image2_singleton_right, EReal.sSup_image2_add, sSup_singleton]
      _ =
          sSup (Set.range (fun x => ((x ⬝ᵥ xStar : ℝ) : EReal) - h x)) -
            (α : EReal) := by
        simp [sub_eq_add_neg]

/-- The Fenchel conjugate of the translated-difference function is
the original conjugate with the affine correction `f x - ⟪x, xStar⟫` when `f x` is finite. -/
lemma fenchelConjugate_translatedDifference
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (xStar : Fin n → ℝ) :
    fenchelConjugate (translatedDifferenceFunctionAt f x) xStar =
      fenchelConjugate f xStar + f x - ((dotProduct x xStar : ℝ) : EReal) := by
  let β : ℝ := (f x).toReal
  have hβ : ((β : ℝ) : EReal) = f x := by
    simp [β, EReal.coe_toReal, hx.1, hx.2]
  have hfun :
      translatedDifferenceFunctionAt f x =
        fun y => f (y - (-x)) - ((β : ℝ) : EReal) := by
    -- Rewrite the translated difference as a translate followed by subtraction of the
    -- finite constant `f x`.
    funext y
    simp [translatedDifferenceFunctionAt, hβ, β, sub_eq_add_neg, add_comm]
  -- Compute the conjugate by applying the translation formula and then the constant-shift formula.
  calc
    fenchelConjugate (translatedDifferenceFunctionAt f x) xStar =
        fenchelConjugate (fun y => f (y - (-x)) - ((β : ℝ) : EReal)) xStar := by
          simp [hfun]
    _ = fenchelConjugate (fun y => f (y - (-x))) xStar + ((β : ℝ) : EReal) := by
          simpa only [EReal.coe_neg, sub_eq_add_neg, neg_neg] using
            congrFun (fenchelConjugate_add_const (fun y => f (y - (-x))) (-β)) xStar
    _ = fenchelConjugate f xStar + ((dotProduct (-x) xStar : ℝ) : EReal) +
          ((β : ℝ) : EReal) := by
          rw [fenchelConjugate_translate (h := f) (a := -x)]
    _ = fenchelConjugate f xStar + ((β : ℝ) : EReal) -
          ((dotProduct x xStar : ℝ) : EReal) := by
          simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = fenchelConjugate f xStar + f x - ((dotProduct x xStar : ℝ) : EReal) := by
          simp [hβ]

/-- The Fenchel conjugate of an affine real-valued map is the
indicator of a singleton, shifted by the affine constant. -/
theorem fenchelConjugate_affine_eq_indicator_add_const
    {n : ℕ}
    (a : AffineMap ℝ (Fin n → ℝ) ℝ) :
    ∃ b : Fin n → ℝ, ∃ β : ℝ,
      (∀ x : Fin n → ℝ, a x = x ⬝ᵥ b - β) ∧
      fenchelConjugate (fun x : Fin n → ℝ => (a x : EReal)) =
        fun xStar : Fin n → ℝ =>
          extendedIndicator ({b} : Set (Fin n → ℝ)) xStar + (β : EReal) := by
  rcases affineMap_exists_dotProduct_sub (h := a) with ⟨b, β, hb⟩
  refine ⟨b, β, hb, ?_⟩
  funext xStar
  refine EReal.eq_of_forall_le_coe_iff ?_
  intro μ
  constructor
  · intro hμ
    by_cases hx : xStar = b
    · have hAff :
          ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar - μ : ℝ) : EReal) ≤ (a x : EReal) :=
        (fenchelConjugate_le_coe_iff_affine_le
          (n := n) (f := fun x : Fin n → ℝ => (a x : EReal)) (b := xStar) (μ := μ)).1 hμ
      have hβ_le : β ≤ μ := by
        have hAtZero := hAff 0
        have hAtZero' : ((-μ : ℝ) : EReal) ≤ ((-β : ℝ) : EReal) := by
          simpa [hb 0] using hAtZero
        exact by
          have hreal : -μ ≤ -β := EReal.coe_le_coe_iff.mp hAtZero'
          linarith
      have hβE : (β : EReal) ≤ (μ : EReal) := by exact_mod_cast hβ_le
      simpa [hx] using hβE
    · have hFalse :
          ¬ fenchelConjugate (fun x : Fin n → ℝ => (a x : EReal)) xStar ≤ (μ : EReal) := by
        intro hle
        have hAff :
            ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar - μ : ℝ) : EReal) ≤ (a x : EReal) :=
          (fenchelConjugate_le_coe_iff_affine_le
            (n := n) (f := fun x : Fin n → ℝ => (a x : EReal)) (b := xStar) (μ := μ)).1 hle
        let d : Fin n → ℝ := xStar - b
        have hd_ne : d ≠ 0 := by
          intro hd0
          apply hx
          have hsub : xStar - b = 0 := by simpa [d] using hd0
          exact sub_eq_zero.mp hsub
        have hdd_nonneg : 0 ≤ d ⬝ᵥ d := dotProduct_self_nonneg d
        have hdd_ne : d ⬝ᵥ d ≠ 0 := dotProduct_self_ne_zero d hd_ne
        have hdd_pos : 0 < d ⬝ᵥ d := lt_of_le_of_ne hdd_nonneg hdd_ne.symm
        let t : ℝ := (|μ - β| + 1) / (d ⬝ᵥ d)
        have hAtT := hAff (t • d)
        have hAtTReal :
            (t • d) ⬝ᵥ xStar - μ ≤ a (t • d) := by
          exact EReal.coe_le_coe_iff.mp hAtT
        have hxStar_decomp : xStar = d + b := by
          exact (sub_add_cancel xStar b).symm
        have hcalc :
            a (t • d) = (t • d) ⬝ᵥ b - β := hb (t • d)
        have hineq : t * (d ⬝ᵥ d) ≤ μ - β := by
          rw [hcalc] at hAtTReal
          have hAtTReal' :
              t * (d ⬝ᵥ xStar) - μ ≤ t * (d ⬝ᵥ b) - β := by
            simpa [dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hAtTReal
          have hxStar_dot : d ⬝ᵥ xStar = d ⬝ᵥ d + d ⬝ᵥ b := by
            calc
              d ⬝ᵥ xStar = d ⬝ᵥ (d + b) := by rw [hxStar_decomp]
              _ = d ⬝ᵥ d + d ⬝ᵥ b := by simp [dotProduct_add]
          rw [hxStar_dot] at hAtTReal'
          nlinarith
        have htd_eq : t * (d ⬝ᵥ d) = |μ - β| + 1 := by
          unfold t
          field_simp [hdd_pos.ne']
        have habs_ge : μ - β ≤ |μ - β| := le_abs_self (μ - β)
        rw [htd_eq] at hineq
        linarith
      exfalso
      exact hFalse hμ
  · intro hμ
    by_cases hx : xStar = b
    · have hβE : (β : EReal) ≤ (μ : EReal) := by
        simpa [hx, extendedIndicator_of_mem, extendedIndicator_of_not_mem] using hμ
      have hβ : β ≤ μ := EReal.coe_le_coe_iff.mp hβE
      refine (fenchelConjugate_le_coe_iff_affine_le
        (n := n) (f := fun x : Fin n → ℝ => (a x : EReal)) (b := xStar) (μ := μ)).2 ?_
      intro x
      have hreal : x ⬝ᵥ b - μ ≤ x ⬝ᵥ b - β := by
        linarith
      simpa [hx, hb x] using (show ((x ⬝ᵥ b - μ : ℝ) : EReal) ≤ ((x ⬝ᵥ b - β : ℝ) : EReal) from by
        exact_mod_cast hreal)
    · exfalso
      simpa [hx, extendedIndicator_of_mem, extendedIndicator_of_not_mem] using hμ

/-- The effective domain of the conjugate of an affine map is the
singleton consisting of its linear part in dot-product coordinates. -/
theorem effectiveDomain_fenchelConjugate_affine
    {n : ℕ}
    (a : AffineMap ℝ (Fin n → ℝ) ℝ) :
    ∃ b : Fin n → ℝ, ∃ β : ℝ,
      (∀ x : Fin n → ℝ, a x = x ⬝ᵥ b - β) ∧
      effectiveDomain (Set.univ : Set (Fin n → ℝ))
        (fenchelConjugate (fun x : Fin n → ℝ => (a x : EReal))) = ({b} : Set (Fin n → ℝ)) := by
  rcases ERealConvex.fenchelConjugate_affine_eq_indicator_add_const a with
    ⟨b, β, hb, hconj⟩
  refine ⟨b, β, hb, ?_⟩
  ext xStar
  by_cases hx : xStar = b
  · simp [hconj, effectiveDomain_eq, hx, extendedIndicator_of_mem, extendedIndicator_of_not_mem]
  · have htop :
        extendedIndicator ({b} : Set (Fin n → ℝ)) xStar + (β : EReal) = (⊤ : EReal) := by
        simp [hx, extendedIndicator_of_mem, extendedIndicator_of_not_mem]
    simp [hconj, effectiveDomain_eq, hx, htop]

end ERealConvex
