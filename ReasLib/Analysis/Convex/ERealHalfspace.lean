/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Dual
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Tactic.FunProp

/-!
# Halfspaces with extended-real bounds

Adding an extended-real offset to a real coordinate linear form gives closed convex
sublevel and superlevel sets at every extended-real threshold. For a finite offset and
threshold, the sets are the usual real halfspaces with the threshold shifted by the
offset. When either is infinite, the sets are empty or the whole coordinate space.
-/

public section

namespace EReal

private lemma coordinateForm_isLinear {k : ℕ} (a : Fin k → ℝ) :
    IsLinearMap ℝ (fun x : Fin k → ℝ => ∑ i, x i * a i) := by
  let L := dotProductEquiv ℝ (Fin k) a
  have hL : (fun x : Fin k → ℝ => ∑ i, x i * a i) = (L : (Fin k → ℝ) → ℝ) := by
    funext x
    change (∑ i, x i * a i) = dotProduct a x
    exact (dotProduct_comm a x).symm
  rw [hL]
  exact L.isLinear

private lemma coordinateForm_continuous {k : ℕ} (a : Fin k → ℝ) :
    Continuous (fun x : Fin k → ℝ => ∑ i, x i * a i) := by
  fun_prop

private lemma coordinateForm_sum_eq_coe {k : ℕ} (a x : Fin k → ℝ) :
    (∑ i, (x i : EReal) * (a i : EReal)) = ((∑ i, x i * a i : ℝ) : EReal) := by
  simpa only [coe_mul] using ereal_sum_coe Finset.univ (fun i => x i * a i)

/-- The superlevel set of a real coordinate linear form translated by an extended-real
offset is closed and convex for every extended-real threshold. -/
theorem isClosed_convex_le_add_coe_dotProduct
    {k : ℕ} (α c : EReal) (a : Fin k → ℝ) :
    IsClosed {x : Fin k → ℝ | α ≤ c + ((∑ i : Fin k, x i * a i) : EReal)} ∧
      Convex ℝ {x : Fin k → ℝ | α ≤ c + ((∑ i : Fin k, x i * a i) : EReal)} := by
  simp_rw [coordinateForm_sum_eq_coe a]
  cases c using EReal.rec <;> cases α using EReal.rec <;>
    simp only [bot_add, top_add_coe, ← coe_add, EReal.coe_le_coe_iff, bot_le, le_top,
      le_bot_iff, top_le_iff, coe_ne_bot, coe_ne_top, top_ne_bot, Set.ofPred_true,
      Set.ofPred_false, isClosed_univ, isClosed_empty, convex_univ, convex_empty, and_self]
  rename_i s r
  have hEq : {x : Fin k → ℝ | r ≤ s + ∑ i, x i * a i} =
      {x : Fin k → ℝ | r - s ≤ ∑ i, x i * a i} := by
    ext x
    simp only [Set.mem_ofPred_eq, _root_.sub_le_iff_le_add, add_comm s]
  rw [hEq]
  exact ⟨isClosed_Ici.preimage (coordinateForm_continuous a),
    convex_halfSpace_ge (coordinateForm_isLinear a) (r - s)⟩

/-- The sublevel set of a real coordinate linear form translated by an extended-real
offset is closed and convex for every extended-real threshold. -/
theorem isClosed_convex_add_coe_dotProduct_le
    {k : ℕ} (α c : EReal) (a : Fin k → ℝ) :
    IsClosed {x : Fin k → ℝ | c + ((∑ i : Fin k, x i * a i) : EReal) ≤ α} ∧
      Convex ℝ {x : Fin k → ℝ | c + ((∑ i : Fin k, x i * a i) : EReal) ≤ α} := by
  simp_rw [coordinateForm_sum_eq_coe a]
  cases c using EReal.rec <;> cases α using EReal.rec <;>
    simp only [bot_add, top_add_coe, ← coe_add, EReal.coe_le_coe_iff, bot_le, le_top,
      le_bot_iff, top_le_iff, coe_ne_bot, coe_ne_top, top_ne_bot, Set.ofPred_true,
      Set.ofPred_false, isClosed_univ, isClosed_empty, convex_univ, convex_empty, and_self]
  rename_i s r
  have hEq : {x : Fin k → ℝ | s + ∑ i, x i * a i ≤ r} =
      {x : Fin k → ℝ | ∑ i, x i * a i ≤ r - s} := by
    ext x
    simp only [Set.mem_ofPred_eq, _root_.le_sub_iff_add_le, add_comm s]
  rw [hEq]
  exact ⟨isClosed_Iic.preimage (coordinateForm_continuous a),
    convex_halfSpace_le (coordinateForm_isLinear a) (r - s)⟩

end EReal
