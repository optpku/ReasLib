/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.Analysis.Convex.TangentCone
public import ReasLib.Analysis.Convex.NormalCone.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.TFAE
import ReasLib.Analysis.Convex.InnerPolarCone.Bipolar
import ReasLib.Analysis.Convex.TangentCone.Interior

/-!
# Polarity of tangent and normal cones

At a point of a convex set in a real Hilbert space, the tangent and normal
cones are negative polars of each other. For a convex set with nonempty
interior, the point is interior exactly when the tangent cone is the whole
space, or equivalently when the normal cone is the singleton containing zero.
In finite dimension these equivalences hold for any convex set at its points.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 6.
-/

public section

open scoped Pointwise

universe u

namespace Set

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- At a point of a convex set in a real Hilbert space, the negative polar cone of the
tangent cone is the normal cone. -/
theorem polarCone_tangentCone_eq_normalCone_of_mem [CompleteSpace H]
    {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hx : x ∈ C) :
    (tangentCone C x)ᵒ⊖ = normalCone C x := by
  let _ := hC_convex
  rw [tangentCone_of_mem hx, normalCone_eq_polarCone_translate_of_mem hx]
  exact polarCone_closure_convexConeHull_eq (C - ({x} : Set H))

/-- At a point of a convex set in a real Hilbert space, the negative polar cone of the
normal cone is the tangent cone. -/
theorem polarCone_normalCone_eq_tangentCone_of_mem [CompleteSpace H]
    {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hx : x ∈ C) :
    (normalCone C x)ᵒ⊖ = tangentCone C x := by
  let D : Set H := C - ({x} : Set H)
  have hD_nonempty : D.Nonempty := by
    have hsub : x - x ∈ D := Set.sub_mem_sub hx (Set.mem_singleton x)
    exact ⟨0, by simpa only [sub_self] using hsub⟩
  have hD_convex : Convex ℝ D := hC_convex.sub (convex_singleton x)
  rw [normalCone_eq_polarCone_translate_of_mem hx, tangentCone_of_mem hx]
  exact polarCone_polarCone_eq_closure_cone_of_nonempty_convex hD_nonempty hD_convex

/-- At a point of a convex set in a real Hilbert space, the tangent cone is the whole space
if and only if the normal cone is the singleton `{0}`. -/
theorem tangentCone_eq_univ_iff_normalCone_eq_singleton_zero_of_mem [CompleteSpace H]
    {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hx : x ∈ C) :
    tangentCone C x = (univ : Set H) ↔ normalCone C x = ({0} : Set H) := by
  constructor
  · intro hT
    rw [← polarCone_tangentCone_eq_normalCone_of_mem hC_convex hx, hT]
    exact polarCone_univ_eq_singleton_zero
  · intro hN
    rw [← polarCone_normalCone_eq_tangentCone_of_mem hC_convex hx, hN]
    exact polarCone_singleton_zero_eq_univ

/-- For a convex set `C` with nonempty interior in a real Hilbert space, a point `x ∈ C`
lies in the interior of `C` if and only if its normal cone is the singleton `{0}`. -/
theorem mem_interior_iff_normalCone_eq_singleton_zero_of_convex [CompleteSpace H]
    {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty)
    (hx : x ∈ C) :
    x ∈ interior C ↔ normalCone C x = ({0} : Set H) :=
  (mem_interior_iff_tangentCone_eq_univ_of_convex hC_convex hC_int_nonempty hx).trans
    (tangentCone_eq_univ_iff_normalCone_eq_singleton_zero_of_mem hC_convex hx)

/-- For a point `x` of a convex set `C` with nonempty interior in a real Hilbert space,
the following are equivalent: `x` lies in the interior, its tangent cone is the whole space,
and its normal cone is the singleton `{0}`. -/
theorem mem_interior_tfae_tangentCone_normalCone [CompleteSpace H]
    {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hC_int_nonempty : (interior C).Nonempty)
    (hx : x ∈ C) :
    List.TFAE
      [ x ∈ interior C,
        tangentCone C x = (univ : Set H),
        normalCone C x = ({0} : Set H) ] := by
  tfae_have 1 ↔ 2 := mem_interior_iff_tangentCone_eq_univ_of_convex hC_convex hC_int_nonempty hx
  tfae_have 2 ↔ 3 := tangentCone_eq_univ_iff_normalCone_eq_singleton_zero_of_mem hC_convex hx
  tfae_finish

/-- If the normal cone at a point `x` of a convex set `C` in a finite-dimensional real
inner-product space is the singleton `{0}`, then `x` lies in the interior of `C`. -/
theorem mem_interior_of_normalCone_eq_singleton_zero_of_finiteDimensional
    [FiniteDimensional ℝ H] {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hx : x ∈ C)
    (hN : normalCone C x = ({0} : Set H)) :
    x ∈ interior C := by
  let A : AffineSubspace ℝ H := affineSpan ℝ C
  have hxA : x ∈ (A : Set H) := subset_affineSpan ℝ C hx
  have horth_subset : (↑A.directionᗮ : Set H) ⊆ normalCone C x := by
    intro u hu
    refine mem_normalCone_iff.mpr ⟨hx, fun y hy ↦ ?_⟩
    have hyA : y ∈ (A : Set H) := subset_affineSpan ℝ C hy
    have hdir : y - x ∈ A.direction := A.vsub_mem_direction hyA hxA
    exact le_of_eq (Submodule.inner_right_of_mem_orthogonal hdir hu)
  have horth_eq_bot : A.directionᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have huN := horth_subset hu
    rw [hN] at huN
    exact Set.mem_singleton_iff.mp huN
  have hdir_top : A.direction = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth_eq_bot
  have hA_top : A = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxA⟩).mp hdir_top
  have hC_int_nonempty : (interior C).Nonempty :=
    hC_convex.interior_nonempty_iff_affineSpan_eq_top.mpr hA_top
  exact (mem_interior_iff_normalCone_eq_singleton_zero_of_convex hC_convex hC_int_nonempty hx).mpr hN

/-- For a point `x` of a convex set `C` in a finite-dimensional real inner-product space,
the following are equivalent: `x` lies in the interior, its tangent cone is the whole space,
and its normal cone is the singleton `{0}`. -/
theorem mem_interior_tfae_tangentCone_normalCone_of_finiteDimensional
    [FiniteDimensional ℝ H] {C : Set H} {x : H} (hC_convex : Convex ℝ C) (hx : x ∈ C) :
    List.TFAE
      [ x ∈ interior C,
        tangentCone C x = (univ : Set H),
        normalCone C x = ({0} : Set H) ] := by
  tfae_have 1 ↔ 3 := by
    constructor
    · intro hx_int
      exact
        (mem_interior_iff_normalCone_eq_singleton_zero_of_convex hC_convex ⟨x, hx_int⟩ hx).mp
          hx_int
    · exact mem_interior_of_normalCone_eq_singleton_zero_of_finiteDimensional hC_convex hx
  tfae_have 2 ↔ 3 := tangentCone_eq_univ_iff_normalCone_eq_singleton_zero_of_mem hC_convex hx
  tfae_finish

end Set
