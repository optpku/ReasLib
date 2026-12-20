/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Analysis.LocallyConvex.Separation
import ReasLib.LinearAlgebra.Matrix.Dual

/-!
# The bipolar theorem for convex sets

The polar of a set in a real vector space is closed in the weak topology
on the algebraic dual induced by point evaluation. In a locally convex
space, separation gives the bipolar identity for closed convex sets
containing the origin.

The module also gives coordinate versions for the dot-product pairing.
Every set is contained in its coordinate bipolar, with equality for
closed convex sets containing the origin.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 14 and 15.
-/

@[expose] public section

/-- The algebraic dual with the weak topology induced by evaluation at primal vectors. -/
abbrev Module.Dual.WeakEval (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  WeakBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

open scoped Pointwise

/-- Under the weak topology on the algebraic dual induced by evaluation, polar sets are closed. -/
theorem isClosed_polar (C : Set E) :
    @IsClosed (Module.Dual.WeakEval E) (WeakBilin.instTopologicalSpace _) (polar C) := by
  classical
  rw [polar_eq_iInter_halfspaces]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  exact isClosed_le (WeakBilin.eval_continuous (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)).flip x)
    continuous_const

/-- The bipolar identity for closed convex sets containing the origin. -/
lemma section14_bipolar_eq_of_closed_convex
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C : Set E} (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hC0 : (0 : E) ∈ C) :
    {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} = C := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    by_contra hxC
    obtain ⟨f, u, hfu, hux⟩ :=
      geometric_hahn_banach_closed_point (E := E) (s := C) (x := x) hCconv hCclosed hxC
    have hu_pos : 0 < u := by
      simpa using (hfu 0 hC0)
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    let φ : Module.Dual ℝ E := (1 / u) • (f : Module.Dual ℝ E)
    have hφ : φ ∈ polar (E := E) C := by
      refine (mem_polar_iff (E := E) (C := C) (φ := φ)).2 ?_
      intro a ha
      have hau : f a < u := hfu a ha
      have hmul : (1 / u) * f a < 1 := by
        have : (1 / u) * f a < (1 / u) * u :=
          mul_lt_mul_of_pos_left hau (one_div_pos.2 hu_pos)
        simpa [one_div, hu_ne] using this
      have : φ a < 1 := by simpa [φ, smul_eq_mul] using hmul
      exact le_of_lt this
    have hφxle : φ x ≤ 1 := hx φ hφ
    have hφxgt : 1 < φ x := by
      have : (1 / u) * u < (1 / u) * f x :=
        mul_lt_mul_of_pos_left hux (one_div_pos.2 hu_pos)
      have : 1 < (1 / u) * f x := by
        simpa [one_div, hu_ne] using this
      simpa [φ, smul_eq_mul] using this
    exact (not_lt_of_ge hφxle) hφxgt
  · intro x hx φ hφ
    exact (mem_polar_iff (E := E) (C := C) (φ := φ)).1 hφ x hx

open scoped Matrix

/-- The bipolar set always contains the original set. -/
lemma subset_coordinate_bipolar {n : ℕ} {C : Set (Fin n → ℝ)} :
    C ⊆
      {x | ∀ xStar ∈ {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1},
        (x ⬝ᵥ xStar : ℝ) ≤ 1} := by
  intro x hx xStar hxStar
  exact hxStar x hx

/-- A closed convex set containing `0` coincides with its bipolar. -/
lemma eq_coordinate_bipolar_of_isClosed_convex_zero_mem {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ C) :
    C =
      {x | ∀ xStar ∈ {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1},
        (x ⬝ᵥ xStar : ℝ) ≤ 1} := by
  ext x
  constructor
  · intro hx
    exact subset_coordinate_bipolar (C := C) hx
  · intro hx
    have hbip :
        {x : Fin n → ℝ | ∀ φ ∈ polar (E := Fin n → ℝ) C, φ x ≤ 1} = C :=
      section14_bipolar_eq_of_closed_convex (E := Fin n → ℝ) hCclosed hCconv hC0
    have hx' :
        x ∈ {x : Fin n → ℝ | ∀ φ ∈ polar (E := Fin n → ℝ) C, φ x ≤ 1} := by
      intro φ hφ
      let xStar : Fin n → ℝ := fun i => φ (Pi.single i 1)
      have hxStar :
          xStar ∈ {xStar | ∀ y ∈ C, (y ⬝ᵥ xStar : ℝ) ≤ 1} := by
        intro y hy
        have hyφ : φ y ≤ 1 := (mem_polar_iff (E := Fin n → ℝ) (C := C) (φ := φ)).1 hφ y hy
        have hφy : φ y = (y ⬝ᵥ xStar : ℝ) := by
          simpa [xStar] using (linearMap_eq_dotProduct_piSingle (f := φ) y)
        simpa [hφy] using hyφ
      have hxle : (x ⬝ᵥ xStar : ℝ) ≤ 1 := hx xStar hxStar
      have hφx : φ x = (x ⬝ᵥ xStar : ℝ) := by
        simpa [xStar] using (linearMap_eq_dotProduct_piSingle (f := φ) x)
      simpa [hφx] using hxle
    simpa [hbip] using hx'
