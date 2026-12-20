/-
Copyright (c) 2025 Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, fixed-point-iterations-in-lean, Yantao Li
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
-/
import ReasLib.Analysis.InnerProductSpace.FixedPointIteration.Nonexpansive.Definitions
import ReasLib.Analysis.InnerProductSpace.Quasinonexpansive

/-!
# Fixed points of quasinonexpansive maps

The fixed points of a quasinonexpansive map in a closed convex domain form a closed convex set.
Nonexpansiveness on a domain implies quasinonexpansiveness there.
-/

open Function
namespace Nonexpansive_operator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `T` is quasinonexpansive on a nonempty closed convex set `D`, then its
fixed-point set `C = Fix T ∩ D` within `D` is closed and convex. -/
theorem quasinonexpansive_fixedPoint_closed_convex
  {C D : Set H} (hD_closed : IsClosed D) (hD_convex : Convex ℝ D) (hD_nonempty : D.Nonempty)
  {T : H → H} (hT : QuasiNonexpansiveOn T D) (hC : C = Fix T ∩ D) : IsClosed C ∧ Convex ℝ C := by
  have hT' : QuasinonexpansiveOn D T := by
    apply quasinonexpansiveOn_iff.mpr
    intro x hx y hy
    obtain ⟨hyD, hyFix⟩ := mem_fixedPointSetOn_iff.mp hy
    exact hT hx ⟨hyFix, hyD⟩
  rw [hC, Set.inter_comm (Fix T) D, ← fixedPointSetOn_eq_inter_fixedPoints D T]
  exact hT'.isClosed_and_convex_fixedPointSetOn hD_closed hD_convex

end Nonexpansive_operator

open Nonexpansive_operator
variable {α : Type*} [NormedAddCommGroup α]

/-- A nonexpansive self-map on `D` does not increase the distance from any point of `D`
to any fixed point in `D`. -/
theorem nonexpansive_quasinonexpansive {D : Set α} {T : α → α}
  (hT_nonexp : NonexpansiveOn T D) : QuasiNonexpansiveOn T D := by
  intro x hx y hy
  obtain ⟨hyFix, hyD⟩ := hy
  exact quasinonexpansiveOn_iff.mp (LipschitzOnWith.quasinonexpansiveOn hT_nonexp)
    x hx y (mem_fixedPointSetOn_iff.mpr ⟨hyD, hyFix⟩)
