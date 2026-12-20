/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.StructuredObjective
import ReasLib.Analysis.Convex.CrossPolytopeGeometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Max representations of absolute affine residuals

The largest absolute residual of finitely many affine functionals can be
expressed as a supremum of weighted residuals over the `ℓ¹` unit ball,
or with signed coefficients obtained from a simplex. The explicit max
structure uses a linear coupling and penalty. The induced penalty on a dual
vector is the infimum of the coefficient costs over its admissible representations.
-/

public section

open scoped BigOperators

/-- The image of a predicate-defined set consists of the values at points satisfying the predicate. -/
private lemma image_eq_setOf_exists_eq {α : Type*} (g : α → ℝ) (p : α → Prop) :
    g '' {x | p x} = {r : ℝ | ∃ x, p x ∧ r = g x} := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Subtracting the linear penalty from the coupling evaluates to the signed sum of the
affine residuals. -/
private lemma affineResidual_coupling_eval {E1 : Type*} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    {m : ℕ} (a : Fin m → E1 →L[ℝ] ℝ) (b : Fin m → ℝ) (x : E1) (u : Fin m → ℝ) :
    let projCLM : Fin m → (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ)
    (∑ j, (a j).smulRight (projCLM j)) x u - (∑ j, (b j) • (projCLM j)) u =
      ∑ j, u j * (a j x - b j) := by
  classical
  dsimp only
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- In positive dimension, the maximal absolute affine residual is a maximum over the
`ℓ¹` unit ball with a continuous linear coupling and a linear penalty. -/
private lemma maxAbs_admitsExplicitMaxStructure_succ {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] {m : ℕ}
    (a : Fin (Nat.succ m) → E1 →L[ℝ] ℝ) (b : Fin (Nat.succ m) → ℝ) :
    AdmitsExplicitMaxStructure.{_,0} (Q1 := Set.univ)
      (fun x => sSup (Set.range (fun j : Fin (Nat.succ m) => |a j x - b j|))) := by
  classical
  let projCLM : Fin (Nat.succ m) → (Fin (Nat.succ m) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ)
  let A : E1 →L[ℝ] ((Fin (Nat.succ m) → ℝ) →L[ℝ] ℝ) :=
    ∑ j, (a j).smulRight (projCLM j)
  let penalty : (Fin (Nat.succ m) → ℝ) →L[ℝ] ℝ := ∑ j, b j • projCLM j
  obtain ⟨hclosed, hconv, hbdd⟩ := CrossPolytope.closed_convex_bounded (Nat.succ m)
  refine ⟨(Fin (Nat.succ m) → ℝ), inferInstance, inferInstance, inferInstance,
    octahedron (Nat.succ m), hclosed, hconv, hbdd, A, fun _ => 0,
    continuous_const.continuousOn, convexOn_const 0 convex_univ, penalty,
    penalty.continuous.continuousOn, penalty.toLinearMap.convexOn hconv, ?_⟩
  intro x _
  have hslice : (fun u => A x u - penalty u) = fun u => ∑ j, u j * (a j x - b j) := by
    funext u
    exact affineResidual_coupling_eval a b x u
  rw [zero_add, hslice]
  change sSup (Set.range (fun j => |a j x - b j|)) =
    sSup ((fun u => ∑ j, u j * (a j x - b j)) ''
      {u | u ∈ octahedron (Nat.succ m)})
  rw [image_eq_setOf_exists_eq]
  exact CrossPolytope.sSup_abs_eq_sSup_dotProduct _

/-- The maximal absolute residual of finitely many continuous affine functionals admits
an explicit max structure. The conjugate-style penalty is the infimum of the coefficient
cost over the `ℓ¹` unit ball subject to the dual-vector equation. The residual value has
both an `ℓ¹`-ball formula and a signed simplex formula. -/
theorem maxAbs_affine_explicit_max_structure {E1 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] {m : ℕ}
    (a : Fin m → E1 →L[ℝ] ℝ) (b : Fin m → ℝ) :
    let f : E1 → ℝ := fun x => sSup (Set.range (fun j : Fin m => |a j x - b j|))
    AdmitsExplicitMaxStructure.{_,0} (Q1 := Set.univ) f ∧
      (∃ phihat : (E1 →L[ℝ] ℝ) → ℝ,
        ∀ u : (E1 →L[ℝ] ℝ),
          phihat u =
            sInf { r : ℝ |
              ∃ s : Fin m → ℝ,
                u = Finset.univ.sum (fun j => s j • a j) ∧
                (Finset.univ.sum (fun j => |s j|) ≤ 1) ∧
                r = Finset.univ.sum (fun j => s j * b j) }) ∧
      (∀ x : E1,
        f x =
          sSup { r : ℝ |
            ∃ u : Fin m → ℝ,
              (Finset.univ.sum (fun j => |u j|) ≤ 1) ∧
              r = Finset.univ.sum (fun j => u j * (a j x - b j)) }) ∧
      (∀ x : E1,
        f x =
          sSup { r : ℝ |
            ∃ u1 u2 : Fin m → ℝ,
              (∀ j, 0 ≤ u1 j) ∧
              (∀ j, 0 ≤ u2 j) ∧
              (Finset.univ.sum (fun j => (u1 j + u2 j)) = 1) ∧
              r = Finset.univ.sum (fun j => (u1 j - u2 j) * (a j x - b j)) }) := by
  classical
  cases m with
  | zero =>
      simp
      refine ⟨?_, ?_⟩
      · refine ⟨ULift ℝ, ?_, ?_, ?_, ?_⟩
        · infer_instance
        · infer_instance
        · infer_instance
        refine ⟨({(0 : ULift ℝ)} : Set (ULift ℝ)), ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · simp
        refine ⟨0, ?_⟩
        refine ⟨fun _ : E1 => (0:ℝ), ?_, ?_, ?_⟩
        · exact (continuous_const.continuousOn :
            ContinuousOn (fun _ : E1 => (0:ℝ)) (Set.univ : Set E1))
        · exact (convexOn_const (s := (Set.univ : Set E1)) (c := (0:ℝ))
            (convex_univ : Convex ℝ (Set.univ : Set E1)))
        refine ⟨fun _ : ULift ℝ => (0:ℝ), ?_, ?_, ?_⟩
        · exact (continuous_const.continuousOn :
            ContinuousOn (fun _ : ULift ℝ => (0:ℝ)) ({(0 : ULift ℝ)} : Set (ULift ℝ)))
        · exact (convexOn_const (s := ({(0 : ULift ℝ)} : Set (ULift ℝ))) (c := (0:ℝ))
            (convex_singleton (0 : ULift ℝ)))
        · intro x hx
          simp
      · refine ⟨fun _ => (0:ℝ), ?_⟩
        intro u
        by_cases h : u = 0
        · simp [h]
        · simp [h]
  | succ m =>
      dsimp
      refine ⟨?_, ?_⟩
      · exact maxAbs_admitsExplicitMaxStructure_succ (a := a) (b := b)
      · refine ⟨?_, ?_⟩
        · refine ⟨fun u => sInf { r : ℝ |
            ∃ s : Fin (Nat.succ m) → ℝ,
              u = Finset.univ.sum (fun j => s j • a j) ∧
              (Finset.univ.sum (fun j => |s j|) ≤ 1) ∧
              r = Finset.univ.sum (fun j => s j * b j) }, ?_⟩
          intro u
          rfl
        · refine ⟨?_, ?_⟩
          · intro x
            exact CrossPolytope.sSup_abs_eq_sSup_dotProduct (fun j => a j x - b j)
          · intro x
            have hset :
                {r : ℝ | ∃ u : Fin (Nat.succ m) → ℝ,
                    (Finset.univ.sum (fun j => |u j|) ≤ 1) ∧
                    r = Finset.univ.sum (fun j => u j * (a j x - b j))} =
                  {r : ℝ | ∃ u1 u2 : Fin (Nat.succ m) → ℝ,
                    (∀ j, 0 ≤ u1 j) ∧
                    (∀ j, 0 ≤ u2 j) ∧
                    (Finset.univ.sum (fun j => (u1 j + u2 j)) = 1) ∧
                    r = Finset.univ.sum (fun j => (u1 j - u2 j) * (a j x - b j))} := by
              exact CrossPolytope.dotProduct_valueSet_eq_signedSimplex (fun j => a j x - b j)
            rw [← hset]
            exact CrossPolytope.sSup_abs_eq_sSup_dotProduct (fun j => a j x - b j)
