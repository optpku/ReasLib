/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.QuadraticForm
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.AffinePrecomp
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.InnerProductSpace.Quadratic.Spectral
import ReasLib.LinearAlgebra.Matrix.DiagonalPullback

/-!
# Partial quadratic convex functions

A partial quadratic convex function is a positive semidefinite quadratic
plus an affine term on an affine subspace, with value `⊤` off that
subspace. An elementary partial quadratic has a nonnegative diagonal
quadratic and a linear subspace as domain.

The module shows that elementary partial quadratics are proper convex
functions. It characterizes general partial quadratics by an invertible
linear change of coordinates after translation, applied to an elementary
partial quadratic, and the addition of a finite affine term.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ERealConvex

/-- A proper convex function is partial quadratic if it equals a nonnegative quadratic term
plus an affine term and the extended indicator of an affine subspace. -/
def IsPartialQuadraticConvexFunction (n : Nat) (f : (Fin n → Real) → EReal) : Prop :=
  ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f ∧
    ∃ (Q : (Fin n → Real) →ₗ[ℝ] (Fin n → Real)) (b : Fin n → Real) (c : Real)
        (M : AffineSubspace ℝ (Fin n → Real)),
      (∀ x : Fin n → Real, 0 ≤ x ⬝ᵥ Q x) ∧
        f =
          fun x =>
            quadraticHalfLinear n Q x + ((x ⬝ᵥ b : Real) : EReal) + (c : EReal) +
              extendedIndicator (M : Set (Fin n → Real)) x

/-- An elementary partial quadratic convex function is a diagonal half-quadratic with
nonnegative coefficients plus the extended indicator of a linear subspace. -/
def IsElementaryPartialQuadraticConvexFunction (n : Nat) (h : (Fin n → Real) → EReal) : Prop :=
  ∃ (d : Fin n → Real) (L : Submodule ℝ (Fin n → Real)),
    (∀ i : Fin n, 0 ≤ d i) ∧
      h =
        fun x =>
          (((1 / 2 : Real) * (∑ i : Fin n, d i * (x i) ^ 2) : Real) : EReal) +
            extendedIndicator (L : Set (Fin n → Real)) x

end ERealConvex

/-- A weighted diagonal quadratic function with nonnegative weights is a proper convex function
on `ℝ^n`. -/
lemma properConvexFunctionOn_diagonalQuadratic {n : Nat} (d : Fin n → Real)
    (hd : ∀ i : Fin n, 0 ≤ d i) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x =>
        (((1 / 2 : Real) * (∑ i : Fin n, d i * (x i) ^ 2) : Real) : EReal)) := by
  let q : (Fin n → Real) → Real :=
    fun x => (1 / 2 : Real) * ∑ i : Fin n, d i * (x i) ^ 2
  have hsq : ConvexOn ℝ Set.univ (fun x : Real => x ^ 2) :=
    Even.convexOn_pow (by decide : Even (2 : Nat))
  have hq : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hterm (i : Fin n) :
        d i * ((a * x i + b * y i) ^ 2) ≤
          a * (d i * (x i) ^ 2) + b * (d i * (y i) ^ 2) := by
      have h := hsq.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
      simpa [smul_eq_mul, mul_add, mul_left_comm] using
        mul_le_mul_of_nonneg_left h (hd i)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (1 / 2 : Real) * (∑ i, d i * (a * x i + b * y i) ^ 2) ≤
          (1 / 2 : Real) * (∑ i, (a * (d i * (x i) ^ 2) + b * (d i * (y i) ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  refine ⟨convexFunctionOn_of_convexOn_real hq, ?_, ?_⟩
  · exact ⟨(0, q 0), mem_epigraph_univ_iff.mpr le_rfl⟩
  · intro x _
    exact EReal.coe_ne_bot _

namespace ERealConvex

/-- Elementary partial quadratic convex functions are proper convex on `Set.univ`. -/
lemma IsElementaryPartialQuadraticConvexFunction.properConvexFunctionOn {n : Nat}
    {h : (Fin n → Real) → EReal} (hElem : IsElementaryPartialQuadraticConvexFunction n h) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) h := by
  rcases hElem with ⟨d, L, hd, rfl⟩
  have hq := properConvexFunctionOn_diagonalQuadratic d hd
  have hind := properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty
    L.convex (show (L : Set (Fin n → Real)).Nonempty from ⟨0, L.zero_mem⟩)
  refine ⟨convexFunctionOn_add_of_proper hq hind, ?_, ?_⟩
  · refine ⟨(0, 0), mem_epigraph_univ_iff.mpr ?_⟩
    simp [extendedIndicator_of_mem L.zero_mem]
  · intro x hx
    exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hind.2.2 x hx⟩

/-- A partial quadratic convex function is exactly an elementary partial quadratic convex
function in affine coordinates `A (x - a)`, plus a finite affine term. -/
theorem isPartialQuadraticConvexFunction_iff_exists_elementary_affine (n : Nat)
    (f : (Fin n → Real) → EReal) :
    IsPartialQuadraticConvexFunction n f ↔
      ∃ (h : (Fin n → Real) → EReal) (A : (Fin n → Real) ≃ₗ[ℝ] (Fin n → Real))
        (a aStar : Fin n → Real) (α : Real),
        IsElementaryPartialQuadraticConvexFunction n h ∧
          f =
            fun x =>
              h (A (x - a)) + ((x ⬝ᵥ aStar : Real) : EReal) + (α : EReal) := by
  classical
  constructor
  · intro hf
    rcases hf with ⟨hfprop, Q, b, c, M, hpsd, hfEq⟩
    -- Extract a base point `a ∈ M` from properness.
    let r : (Fin n → Real) → EReal :=
      fun x => quadraticHalfLinear n Q x + ((x ⬝ᵥ b : Real) : EReal) + (c : EReal)
    have hr_ne_bot : ∀ x : Fin n → Real, r x ≠ (⊥ : EReal) := by
      intro x
      have :
          r x =
            (((1 / 2 : Real) * (x ⬝ᵥ Q x) + (x ⬝ᵥ b) + c : Real) : EReal) := by
        simp [r, quadraticHalfLinear]
      simpa [this] using
        (EReal.coe_ne_bot ((1 / 2 : Real) * (x ⬝ᵥ Q x) + (x ⬝ᵥ b) + c))
    have hMne : ∃ a : Fin n → Real, a ∈ M := by
      refine
        exists_mem_affineSubspace_of_proper_of_eq_indicator (f := f) (r := r) (M := M) hfprop
          hr_ne_bot ?_
      -- The `r` term is exactly the finite part of the given representation of `f`.
      simpa [r] using hfEq
    rcases hMne with ⟨a, haM⟩
    have hind :
        ∀ x : Fin n → Real,
          extendedIndicator (M : Set (Fin n → Real)) x =
            extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) :=
      extendedIndicator_affineSubspace_eq_direction_sub (M := M) haM
    have hfEq' :
        f =
          fun x =>
            quadraticHalfLinear n Q x + ((x ⬝ᵥ b : Real) : EReal) + (c : EReal) +
              extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) := by
      funext x
      simp [hfEq, hind x]
    -- Symmetrize and diagonalize the quadratic term, transport the direction,
    -- and collect the finite affine terms.
    rcases linearMap_symmPart_dotProduct_preserves_quadratic (n := n) Q with
      ⟨Qs, hQs_symm, hQs_quad⟩
    have hpsdQs : ∀ x : Fin n → Real, 0 ≤ x ⬝ᵥ Qs x := by
      intro x
      simpa [hQs_quad x] using hpsd x
    have hfEqQs :
        f =
          fun x =>
            quadraticHalfLinear n Qs x + ((x ⬝ᵥ b : Real) : EReal) + (c : EReal) +
              extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) := by
      funext x
      -- `quadraticHalfLinear` depends only on `x ⬝ᵥ Q x`.
      have hq :
          quadraticHalfLinear n Q x = quadraticHalfLinear n Qs x := by
        simp [quadraticHalfLinear, hQs_quad x]
      simp [hfEq', hq]
    -- Translate the symmetric quadratic term so everything depends on `(x - a)`.
    have htrans :
        ∀ x : Fin n → Real,
          quadraticHalfLinear n Qs x =
            quadraticHalfLinear n Qs (x - a) + ((x ⬝ᵥ Qs a : Real) : EReal) +
              (((-(1 / 2 : Real)) * (a ⬝ᵥ Qs a) : Real) : EReal) :=
      quadraticHalfLinear_translate_of_dotProduct_symmetric (Q := Qs) hQs_symm a
    -- Diagonalize the dot-product symmetric positive semidefinite operator `Qs`.
    rcases
        exists_linearEquiv_diagonalize_psd_dotProduct (n := n) (Q := Qs) hQs_symm hpsdQs with
      ⟨A, d, hd, hdiag⟩
    -- Transport the direction submodule by `A.symm` so that it matches the `A (x-a)` coordinates.
    let L' : Submodule ℝ (Fin n → Real) := (M.direction).comap (A.symm.toLinearMap)
    let h : (Fin n → Real) → EReal :=
      fun z =>
        (((1 / 2 : Real) * (∑ i : Fin n, d i * (z i) ^ 2) : Real) : EReal) +
          extendedIndicator (L' : Set (Fin n → Real)) z
    refine ⟨h, A, a, (Qs a + b), (c + (-(1 / 2 : Real)) * (a ⬝ᵥ Qs a)), ?_, ?_⟩
    · refine ⟨d, L', hd, rfl⟩
    · -- Rewrite `f` into the required normal form.
      funext x
      have hquad :
          quadraticHalfLinear n Qs (x - a) =
            (((1 / 2 : Real) * (∑ i : Fin n, d i * (A (x - a) i) ^ 2) : Real) : EReal) := by
        unfold quadraticHalfLinear
        -- Rewrite the quadratic form using the diagonalization identity.
        rw [hdiag (x - a)]
      have hind :
          extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) =
            extendedIndicator (L' : Set (Fin n → Real)) (A (x - a)) := by
        -- Use `extendedIndicator_submodule_comap_linearEquiv` with `A.symm`.
        have :=
          extendedIndicator_submodule_comap_linearEquiv (n := n) (L := M.direction) (A := A.symm)
            (A (x - a))
        -- The lemma gives `indicator L' (A (x-a)) = indicator (M.direction) (x-a)`.
        simpa [L'] using this.symm
      -- Assemble all pieces without letting `simp` expand dot products aggressively.
      calc
        f x =
            quadraticHalfLinear n Qs x + ((x ⬝ᵥ b : Real) : EReal) + (c : EReal) +
              extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) := by
              simp [hfEqQs, add_assoc]
        _ =
            quadraticHalfLinear n Qs (x - a) + ((x ⬝ᵥ Qs a : Real) : EReal) +
                (((-(1 / 2 : Real)) * (a ⬝ᵥ Qs a) : Real) : EReal) +
              ((x ⬝ᵥ b : Real) : EReal) + (c : EReal) +
                extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) := by
              -- Rewrite the quadratic term using `htrans`.
              simp [htrans x, add_left_comm, add_comm]
        _ =
            quadraticHalfLinear n Qs (x - a) +
                extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) +
              ((x ⬝ᵥ (Qs a + b) : Real) : EReal) +
                ((c + (-(1 / 2 : Real)) * (a ⬝ᵥ Qs a) : Real) : EReal) := by
              -- Collect linear and constant terms.
              simp [dotProduct_add, add_assoc, add_left_comm, add_comm]
        _ =
            h (A (x - a)) + ((x ⬝ᵥ (Qs a + b) : Real) : EReal) +
              ((c + (-(1 / 2 : Real)) * (a ⬝ᵥ Qs a) : Real) : EReal) := by
              -- Rewrite the quadratic+indicator part into `h (A (x - a))`,
              -- then add the affine term.
              have hcore :
                  quadraticHalfLinear n Qs (x - a) +
                      extendedIndicator (M.direction : Set (Fin n → Real)) (x - a) =
                    h (A (x - a)) := by
                dsimp [h]
                rw [hquad, hind, EReal.coe_mul]
              simpa using
                congrArg
                  (fun t =>
                    t + ((x ⬝ᵥ (Qs a + b) : Real) : EReal) +
                      ((c + (-(1 / 2 : Real)) * (a ⬝ᵥ Qs a) : Real) : EReal)) hcore
  · rintro ⟨h, A, a, aStar, α, hElem, hfEq⟩
    -- The reverse direction requires pushing the elementary diagonal quadratic and linear-subspace
    -- indicator through an affine change of variables, and rewriting it in the defining
    -- `q + δ(·|M)` form of `IsPartialQuadraticConvexFunction`.
    -- First, establish proper convexity of `f` from the assumed normal form.
    have hhprop : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) h :=
      hElem.properConvexFunctionOn
    have hhA :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => h (A x)) :=
      properConvexFunctionOn_precomp_linearEquiv (n := n) (A := A) hhprop
    have hhAT :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => h (A (x - a))) :=
      properConvexFunctionOn_translate (n := n) (a := a) hhA
    have hAffine :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
          (fun x => ((x ⬝ᵥ aStar + α : Real) : EReal)) :=
      properConvexFunctionOn_affine_dotProduct (n := n) (v := aStar) (α := α)
    have hfConvex :
        ConvexFunctionOn (Set.univ : Set (Fin n → Real))
          (fun x => h (A (x - a)) + ((x ⬝ᵥ aStar + α : Real) : EReal)) := by
      exact
        convexFunctionOn_add_of_proper (n := n) (f1 := fun x => h (A (x - a)))
          (f2 := fun x => ((x ⬝ᵥ aStar + α : Real) : EReal)) hhAT hAffine
    have hfEq' :
        f =
          fun x =>
            h (A (x - a)) + ((x ⬝ᵥ aStar + α : Real) : EReal) := by
      funext x
      -- Combine the linear and constant terms into a single real coercion.
      simp [hfEq, add_assoc, add_comm, sub_eq_add_neg]
    have hf_notbot :
        ∀ x ∈ (Set.univ : Set (Fin n → Real)), f x ≠ (⊥ : EReal) := by
      intro x hx
      -- Both summands are never `⊥`.
      have h1 : h (A (x - a)) ≠ (⊥ : EReal) := hhAT.2.2 x (by simp)
      have h2 : ((x ⬝ᵥ aStar + α : Real) : EReal) ≠ (⊥ : EReal) := by simp
      simpa [hfEq', add_assoc] using EReal.add_ne_bot_iff.mpr ⟨h1, h2⟩
    have hf_epi : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := by
      -- Extract a point in the epigraph of `h` and transport it through `x ↦ A (x - a)`.
      rcases hhprop.2.1 with ⟨p, hp⟩
      have hp_mem : (Set.univ : Set (Fin n → Real)) p.1 ∧ h p.1 ≤ (p.2 : EReal) := by
        simpa [epigraph] using hp
      have hp_le : h p.1 ≤ (p.2 : EReal) := hp_mem.2
      let x0 : Fin n → Real := A.symm p.1 + a
      let μ0 : Real := p.2 + (x0 ⬝ᵥ aStar) + α
      refine ⟨(x0, μ0), ?_⟩
      have hx0 : (Set.univ : Set (Fin n → Real)) x0 := by trivial
      have hAx0 : A (x0 - a) = p.1 := by
        simp [x0, sub_eq_add_neg, add_left_comm, add_comm]
      have hle1 : h (A (x0 - a)) ≤ (p.2 : EReal) := by simpa [hAx0] using hp_le
      have hle2 :
          h (A (x0 - a)) + ((x0 ⬝ᵥ aStar + α : Real) : EReal) ≤ (μ0 : EReal) := by
        have :=
          add_le_add_right hle1 ((x0 ⬝ᵥ aStar + α : Real) : EReal)
        -- Rewrite the right-hand side as `μ0`.
        simpa [μ0, add_assoc, add_left_comm, add_comm, EReal.coe_add] using this
      simpa [epigraph, hfEq', hx0] using And.intro hx0 hle2
    have hfprop : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      refine ⟨?_, hf_epi, hf_notbot⟩
      -- Convexity follows from `hfConvex` and `hfEq'`.
      simpa [hfEq'] using hfConvex

    -- Now rewrite `f` in the `q + δ(·|M)` form of `IsPartialQuadraticConvexFunction`.
    rcases hElem with ⟨d, L, hd, hdef⟩
    -- Build `Q` so that `x ⬝ᵥ Q x = ∑ i, d i * (A x i)^2`.
    rcases LinearEquiv.exists_dotProduct_symmetric_diagonal_pullback A d with ⟨Q, hQsymm, hQquad⟩
    let L' : Submodule ℝ (Fin n → Real) := L.comap A.toLinearMap
    let M : AffineSubspace ℝ (Fin n → Real) := AffineSubspace.mk' a L'
    have haM : a ∈ M := by simp [M]
    have hpsdQ : ∀ x : Fin n → Real, 0 ≤ x ⬝ᵥ Q x := by
      intro x
      rw [hQquad x]
      refine Finset.sum_nonneg ?_
      intro i hi
      exact mul_nonneg (hd i) (sq_nonneg (A x i))
    -- Convert the `h`-term into `quadraticHalfLinear` plus an indicator in the original variables.
    have hf_form :
        f =
          fun x =>
            quadraticHalfLinear n Q x + ((x ⬝ᵥ (aStar - Q a) : Real) : EReal) +
                ((α + (1 / 2 : Real) * (a ⬝ᵥ Q a) : Real) : EReal) +
              extendedIndicator (M : Set (Fin n → Real)) x := by
      funext x
      -- Start from the given form of `f`.
      have hf0 :
          f x = h (A (x - a)) + ((x ⬝ᵥ aStar : Real) : EReal) + (α : EReal) := by
        simp [hfEq]
      -- Rewrite `h` using the elementary model.
      have hhx : h (A (x - a)) =
          (((1 / 2 : Real) * (∑ i : Fin n, d i * (A (x - a) i) ^ 2) : Real) : EReal) +
            extendedIndicator (L : Set (Fin n → Real)) (A (x - a)) := by
        simp [hdef]
      -- Replace the diagonal quadratic by `quadraticHalfLinear`.
      have hquad :
          (((1 / 2 : Real) * (∑ i : Fin n, d i * (A (x - a) i) ^ 2) : Real) : EReal) =
            quadraticHalfLinear n Q (x - a) := by
        unfold quadraticHalfLinear
        rw [hQquad (x - a)]
      -- Transport the subspace indicator back through `A`.
      have hind :
          extendedIndicator (L : Set (Fin n → Real)) (A (x - a)) =
            extendedIndicator (L' : Set (Fin n → Real)) (x - a) := by
        have :=
          extendedIndicator_submodule_comap_linearEquiv (n := n) (L := L) (A := A) (x - a)
        -- The lemma gives `indicator L' (x-a) = indicator L (A (x-a))`.
        simpa [L'] using this.symm
      -- Replace `indicator L' (x-a)` by `indicator M x`.
      have hindM :
          extendedIndicator (L' : Set (Fin n → Real)) (x - a) =
            extendedIndicator (M : Set (Fin n → Real)) x := by
        simpa [M] using
          (extendedIndicator_affineSubspace_eq_direction_sub (n := n) (M := M) (a := a)
                haM x).symm
      -- Translate the quadratic term from `(x-a)` to `x` and collect linear/constant terms.
      have htrans :=
        quadraticHalfLinear_translate_sub_of_dotProduct_symmetric (n := n) (Q := Q) hQsymm a x
      have hlin_real :
          (x ⬝ᵥ (aStar - Q a) : Real) = (x ⬝ᵥ aStar : Real) + (x ⬝ᵥ (-Q a) : Real) := by
        calc
          (x ⬝ᵥ (aStar - Q a) : Real) = (x ⬝ᵥ aStar : Real) - (x ⬝ᵥ Q a : Real) := by
            exact dotProduct_sub x aStar (Q a)
          _ = (x ⬝ᵥ aStar : Real) + (x ⬝ᵥ (-Q a) : Real) := by
            have hxneg : (x ⬝ᵥ (-Q a) : Real) = -(x ⬝ᵥ Q a : Real) := by
              exact dotProduct_neg x (Q a)
            simp [sub_eq_add_neg, hxneg]
      have hlin_E :
          ((x ⬝ᵥ (aStar - Q a) : Real) : EReal) =
            ((x ⬝ᵥ aStar : Real) : EReal) + ((x ⬝ᵥ (-Q a) : Real) : EReal) := by
        rw [hlin_real]
        simp [EReal.coe_add]
      have hconst_E :
          ((α + (1 / 2 : Real) * (a ⬝ᵥ Q a) : Real) : EReal) =
            (α : EReal) + (((1 / 2 : Real) * (a ⬝ᵥ Q a) : Real) : EReal) := by
        simp [EReal.coe_add]
      -- Rewrite and finish by associativity/commutativity of addition.
      rw [hf0, hhx, hquad, hind, hindM, htrans]
      -- Expand the collected linear and constant terms on the right-hand side.
      rw [hlin_E, hconst_E]
      abel
    refine ⟨hfprop, ?_⟩
    refine ⟨Q, (aStar - Q a), (α + (1 / 2 : Real) * (a ⬝ᵥ Q a)), M, hpsdQ, ?_⟩
    exact hf_form

end ERealConvex
