/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Tactic.Abel

/-!
# Little-o remainders for affine displacements

If a moving center differs from a fixed center by little-o of a given
scale, and the radial approximation about the moving center has a
little-o error at the same scale, then the approximation about the fixed
center has that error bound as well. When the radial identity holds
eventually, the center displacement alone supplies the remainder.
-/

public section

open Filter
open scoped Asymptotics

namespace Asymptotics.IsLittleO

/-- Little-o remainders for the center displacement and the radial approximation at the same
scale give a little-o remainder for the full displacement from the fixed center. -/
theorem affineRemainder_of_center_and_radial
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {point center direction : ι → V}
    {amplitude : ι → ℝ} {C : V} {scale : ι → ℝ}
    (hcenter : (fun i ↦ center i - C) =o[l] scale)
    (hradial :
      (fun i ↦ point i - center i - amplitude i • direction i) =o[l] scale) :
    (fun i ↦ point i - C - amplitude i • direction i) =o[l] scale := by
  refine (hcenter.add hradial).congr_left ?_
  intro i
  abel

/-- An eventual exact center-plus-amplitude-times-direction identity transports a little-o
center remainder to the full affine displacement remainder at the same scale. -/
theorem affineRemainder_of_eventually_eq
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {point center direction : ι → V}
    {amplitude : ι → ℝ} {C : V} {scale : ι → ℝ}
    (hidentity : ∀ᶠ i in l, point i = center i + amplitude i • direction i)
    (hcenter : (fun i ↦ center i - C) =o[l] scale) :
    (fun i ↦ point i - C - amplitude i • direction i) =o[l] scale := by
  refine hcenter.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hidentity] with i hi
  rw [hi]
  abel

end Asymptotics.IsLittleO
