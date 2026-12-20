/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# Evaluation of continuous multilinear maps

Finite linear combinations expand in any chosen slot. The first and second
slots also have formulas for tuples built by prepending arguments.

Evaluation at the all-ones tuple inverts the canonical equivalence from a real
normed space to continuous multilinear maps on tuples of real scalars. In
particular, the operator norm of the difference of two such maps equals the norm
of their difference evaluated at that tuple.
-/

public section

universe u

namespace ContinuousMultilinearMap

/-- The operator norm of the difference of two continuous multilinear maps on a real scalar
source equals the norm of their difference evaluated at the all-ones tuple. -/
theorem norm_sub_eq_norm_apply_one
    {r : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A B : (ℝ [×r]→L[ℝ] X)) :
    ‖A - B‖ = ‖(A - B) (fun _ : Fin r ↦ (1 : ℝ))‖ := by
  exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) X).symm.norm_map (A - B)).symm

/-- Evaluating the continuous multilinear map associated to `z` by `piFieldEquiv` at the
all-ones tuple recovers `z`. -/
theorem piFieldEquiv_apply_one
    {r : ℕ} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z : X) :
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) X z)
        (fun _ : Fin r ↦ (1 : ℝ)) = z := by
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) X).symm_apply_apply z

section WeightedSums

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {κ : Type*} {n : ℕ}

/-- Expand a finite linear combination in any one argument. -/
theorem map_update_sum_smul {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace 𝕜 (M i)]
    (f : ContinuousMultilinearMap 𝕜 M F) (v : ∀ i, M i) (i : ι)
    (s : Finset κ) (c : κ → 𝕜) (u : κ → M i) :
    f (Function.update v i (∑ j ∈ s, c j • u j)) =
      ∑ j ∈ s, c j • f (Function.update v i (u j)) := by
  let L := f.toContinuousLinearMap v i
  change L (∑ j ∈ s, c j • u j) = ∑ j ∈ s, c j • L (u j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => L.map_smul (c j) (u j)

/-- A linear combination in the first slot, with the tail fixed. -/
theorem map_cons_sum_smul (f : E [×(n + 1)]→L[𝕜] F)
    (s : Finset κ) (c : κ → 𝕜) (u : κ → E) (v : Fin n → E) :
    f (Fin.cons (∑ j ∈ s, c j • u j) v) =
      ∑ j ∈ s, c j • f (Fin.cons (u j) v) := by
  simpa only [Fin.update_cons_zero] using
    f.map_update_sum_smul (Fin.cons (0 : E) v) 0 s c u

/-- The second-slot version follows by fixing the first argument. -/
theorem map_cons_cons_sum_smul (f : E [×(n + 2)]→L[𝕜] F) (x : E)
    (s : Finset κ) (c : κ → 𝕜) (u : κ → E) (v : Fin n → E) :
    f (Fin.cons x (Fin.cons (∑ j ∈ s, c j • u j) v)) =
      ∑ j ∈ s, c j • f (Fin.cons x (Fin.cons (u j) v)) :=
  (f.curryLeft x).map_cons_sum_smul s c u v

end WeightedSums

end ContinuousMultilinearMap
