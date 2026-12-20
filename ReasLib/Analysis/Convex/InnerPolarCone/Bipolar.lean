/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InnerPolarCone
import ReasLib.Analysis.Convex.Cone.Closure
import ReasLib.Analysis.Convex.PolarCone
import ReasLib.Analysis.Convex.PolarSet.Bipolar

/-!
# The bipolar theorem for cones

In a real Hilbert space, a nonempty convex set has double negative polar
equal to the closure of its convex cone hull. In particular, nonempty
closed convex cones are fixed by double polarity. For two nonempty
convex cones, the polar of the intersection of their closures is the
closure of the sum of their polars. For the positive inner dual, the
double dual of an arbitrary set is obtained by adjoining the origin,
forming the convex cone hull, and taking its closure.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapters 6 and 7.
-/

public section

namespace Set

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- A nonempty closed convex strictly positive cone in a complete real inner product
space equals its double negative polar cone. -/
theorem polarCone_polarCone_eq_of_nonempty_of_isClosed_of_convex_of_isCone [CompleteSpace 𝓗]
    (C : Set 𝓗) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (hC_cone : IsPositiveCone C) :
    Cᵒ⊖ᵒ⊖ = C := by
  have hC_zero : (0 : 𝓗) ∈ C :=
    zero_mem_of_nonempty_of_isClosed_of_isPositiveCone hC_nonempty hC_closed hC_cone
  calc
    Cᵒ⊖ᵒ⊖ = (Cᵒ⊖)ᵒ⊙ := polarCone_eq_polarSet_of_isPositiveCone (isPositiveCone_polarCone C)
    _ = Cᵒ⊙ᵒ⊙ := by rw [polarCone_eq_polarSet_of_isPositiveCone hC_cone]
    _ = C := polarSet_polarSet_eq_of_isClosed_of_convex_of_zero_mem C hC_closed hC_convex hC_zero

/-- A set equal to its double negative polar cone is nonempty. -/
theorem nonempty_of_polarCone_polarCone_eq {C : Set 𝓗} (hC : Cᵒ⊖ᵒ⊖ = C) :
    C.Nonempty :=
  hC ▸ polarCone_nonempty (Cᵒ⊖)

/-- A set equal to its double negative polar cone is closed. -/
theorem isClosed_of_polarCone_polarCone_eq {C : Set 𝓗} (hC : Cᵒ⊖ᵒ⊖ = C) :
    IsClosed C :=
  hC ▸ isClosed_polarCone (Cᵒ⊖)

/-- A set equal to its double negative polar cone is convex. -/
theorem convex_of_polarCone_polarCone_eq {C : Set 𝓗} (hC : Cᵒ⊖ᵒ⊖ = C) :
    Convex ℝ C :=
  hC ▸ convex_polarCone (Cᵒ⊖)

/-- A set equal to its double negative polar cone equals its set of strictly positive
real scalar multiples. -/
theorem isPositiveCone_of_polarCone_polarCone_eq {C : Set 𝓗} (hC : Cᵒ⊖ᵒ⊖ = C) :
    IsPositiveCone C :=
  hC ▸ isPositiveCone_polarCone (Cᵒ⊖)

/-- Replacing a set by the closure of its convex-cone hull leaves its negative polar cone
unchanged. -/
theorem polarCone_closure_convexConeHull_eq (C : Set 𝓗) :
    (closure (ConvexCone.hull ℝ C : Set 𝓗))ᵒ⊖ = Cᵒ⊖ :=
  (polarCone_closure_eq (ConvexCone.hull ℝ C : Set 𝓗)).trans (polarCone_convexConeHull_eq C)

/-- The closure of a set's convex-cone hull is contained in its double negative polar cone. -/
theorem closure_convexConeHull_subset_polarCone_polarCone (C : Set 𝓗) :
    closure (ConvexCone.hull ℝ C : Set 𝓗) ⊆ (Cᵒ⊖)ᵒ⊖ := by
  have h := subset_polarCone_polarCone (closure (ConvexCone.hull ℝ C : Set 𝓗))
  rwa [polarCone_closure_convexConeHull_eq C] at h

/-- In a complete real inner product space, every point in the double negative polar cone of
a nonempty set belongs to the closure of its convex-cone hull. -/
theorem mem_closure_convexConeHull_of_mem_polarCone_polarCone [CompleteSpace 𝓗]
    {C : Set 𝓗} (hC_nonempty : C.Nonempty) {x : 𝓗} (hx : x ∈ (Cᵒ⊖)ᵒ⊖) :
    x ∈ closure (ConvexCone.hull ℝ C : Set 𝓗) := by
  let K := ProperCone.closedConvexConeHull C hC_nonempty
  have hK_carrier : (K : Set 𝓗) = closure (ConvexCone.hull ℝ C : Set 𝓗) :=
    ProperCone.coe_closedConvexConeHull C hC_nonempty
  have hK_polar : (K : Set 𝓗)ᵒ⊖ = Cᵒ⊖ :=
    (congrArg polarCone hK_carrier).trans (polarCone_closure_convexConeHull_eq C)
  have hK_cone : IsPositiveCone (K : Set 𝓗) := by
    rw [isPositiveCone_iff_eq_pos_smul]
    apply Subset.antisymm
    · intro y hy
      have hone : (1 : ℝ) ∈ Ioi (0 : ℝ) := by simp
      exact Set.mem_smul.mpr ⟨1, hone, y, hy, one_smul ℝ y⟩
    · intro y hy
      obtain ⟨r, hr, z, hz, rfl⟩ := Set.mem_smul.mp hy
      exact ProperCone.smul_mem K hz (le_of_lt hr)
  have hK_bipolar :=
    polarCone_polarCone_eq_of_nonempty_of_isClosed_of_convex_of_isCone
      (K : Set 𝓗) K.nonempty K.isClosed K.convex hK_cone
  rwa [← hK_polar, hK_bipolar, hK_carrier] at hx

/-- The double negative polar cone of a nonempty convex set in a real Hilbert space is the
closure of its convex-cone hull. -/
theorem polarCone_polarCone_eq_closure_cone_of_nonempty_convex [CompleteSpace 𝓗]
    {C : Set 𝓗} (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C) :
    (Cᵒ⊖)ᵒ⊖ = closure (ConvexCone.hull ℝ C : Set 𝓗) := by
  let _ := hC_convex
  exact Subset.antisymm (fun _ hx ↦ mem_closure_convexConeHull_of_mem_polarCone_polarCone
    hC_nonempty hx) (closure_convexConeHull_subset_polarCone_polarCone C)

open scoped Pointwise

/-- The closure of the convex-cone hull of a convex set stable under strictly positive
scaling equals the closure of the set. -/
private lemma closure_hull_eq_of_convex_of_isPositiveCone {C : Set 𝓗}
    (hC_convex : Convex ℝ C) (hC_cone : IsPositiveCone C) :
    closure (ConvexCone.hull ℝ C : Set 𝓗) = closure C := by
  have hC_scaled := isPositiveCone_iff_eq_pos_smul.mp hC_cone
  congr 1
  rw [ConvexCone.coe_hull_of_convex hC_convex]
  ext x
  constructor
  · rintro ⟨a, ha, hx⟩
    rcases Set.mem_smul_set.mp hx with ⟨y, hy, rfl⟩
    exact hC_scaled.symm ▸ Set.mem_smul.mpr ⟨a, ha, y, hy, rfl⟩
  · intro hx
    rcases Set.mem_smul.mp (hC_scaled ▸ hx) with ⟨a, ha, y, hy, rfl⟩
    exact ⟨a, ha, Set.smul_mem_smul_set hy⟩

/-- In a real Hilbert space, the negative polar cone of the intersection of the closures
of two nonempty convex strictly positive cones is the closure of the pointwise sum of their
negative polar cones. The sum itself need not be closed in infinite dimensions. -/
theorem polarCone_inter_closure_eq_closure_add [CompleteSpace 𝓗] {K₁ K₂ : Set 𝓗}
    (hK₁_nonempty : K₁.Nonempty) (hK₁_convex : Convex ℝ K₁)
    (hK₁_cone : IsPositiveCone K₁)
    (hK₂_nonempty : K₂.Nonempty) (hK₂_convex : Convex ℝ K₂)
    (hK₂_cone : IsPositiveCone K₂) :
    (closure K₁ ∩ closure K₂)ᵒ⊖ = closure (K₁ᵒ⊖ + K₂ᵒ⊖) := by
  let S : Set 𝓗 := K₁ᵒ⊖ + K₂ᵒ⊖
  have hS_nonempty : S.Nonempty := by
    obtain ⟨u₁, hu₁⟩ := polarCone_nonempty K₁
    obtain ⟨u₂, hu₂⟩ := polarCone_nonempty K₂
    exact ⟨u₁ + u₂, Set.mem_add.2 ⟨u₁, hu₁, u₂, hu₂, rfl⟩⟩
  have hS_convex : Convex ℝ S := (convex_polarCone K₁).add (convex_polarCone K₂)
  have hS_cone : IsPositiveCone S := by
    rw [isPositiveCone_iff_eq_pos_smul]
    apply Subset.antisymm
    · intro x hx
      exact Set.mem_smul.mpr ⟨1, by simp, x, hx, one_smul ℝ x⟩
    · intro x hx
      obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_smul.mp hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Set.mem_add.1 hy
      exact Set.mem_add.2
        ⟨a • y₁, (isPositiveCone_polarCone K₁).smul_subset ha (Set.smul_mem_smul_set hy₁),
         a • y₂, (isPositiveCone_polarCone K₂).smul_subset ha (Set.smul_mem_smul_set hy₂),
         (smul_add a y₁ y₂).symm⟩
  have hpolar_sum : Sᵒ⊖ = closure K₁ ∩ closure K₂ := by
    calc
      Sᵒ⊖ = K₁ᵒ⊖ᵒ⊖ ∩ K₂ᵒ⊖ᵒ⊖ :=
        polarCone_add_eq_inter (isPositiveCone_polarCone K₁) (polarCone_nonempty K₁)
          (isPositiveCone_polarCone K₂) (polarCone_nonempty K₂)
      _ = closure (ConvexCone.hull ℝ K₁ : Set 𝓗) ∩ closure (ConvexCone.hull ℝ K₂ : Set 𝓗) := by
        rw [polarCone_polarCone_eq_closure_cone_of_nonempty_convex hK₁_nonempty hK₁_convex,
          polarCone_polarCone_eq_closure_cone_of_nonempty_convex hK₂_nonempty hK₂_convex]
      _ = closure K₁ ∩ closure K₂ := by
        rw [closure_hull_eq_of_convex_of_isPositiveCone hK₁_convex hK₁_cone,
          closure_hull_eq_of_convex_of_isPositiveCone hK₂_convex hK₂_cone]
  calc
    (closure K₁ ∩ closure K₂)ᵒ⊖ = Sᵒ⊖ᵒ⊖ := by rw [hpolar_sum]
    _ = closure (ConvexCone.hull ℝ S : Set 𝓗) :=
      polarCone_polarCone_eq_closure_cone_of_nonempty_convex hS_nonempty hS_convex
    _ = closure (K₁ᵒ⊖ + K₂ᵒ⊖) :=
      closure_hull_eq_of_convex_of_isPositiveCone hS_convex hS_cone

end Set

namespace ProperCone

open scoped Set Pointwise

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- The double negative polar cone of a proper cone in a real Hilbert space is its carrier. -/
theorem polarCone_polarCone_eq (K : ProperCone ℝ 𝓗) :
    (K : Set 𝓗)ᵒ⊖ᵒ⊖ = (K : Set 𝓗) := by
  have hdual : -((K : Set 𝓗)ᵒ⊖) = (ProperCone.innerDual (K : Set 𝓗) : Set 𝓗) :=
    Set.dualCone_eq_innerDual (K : Set 𝓗)
  calc
    (K : Set 𝓗)ᵒ⊖ᵒ⊖ = (ProperCone.innerDual (-((K : Set 𝓗)ᵒ⊖)) : Set 𝓗) :=
      Set.polarCone_eq_innerDual_neg ((K : Set 𝓗)ᵒ⊖)
    _ = (ProperCone.innerDual ((ProperCone.innerDual (K : Set 𝓗) : Set 𝓗)) : Set 𝓗) := by
      rw [hdual]
    _ = (K : Set 𝓗) := by rw [ProperCone.innerDual_innerDual]

open scoped InnerProductSpace

/-- Every set in a real Hilbert space is contained in the carrier of its double negative polar. -/
theorem subset_negativePolar_negativePolar {S : Set 𝓗} :
    S ⊆ negativePolar (negativePolar S : Set 𝓗) := by
  simpa only [Set.polarCone_eq_innerDual_neg] using Set.subset_polarCone_polarCone S

/-- The positive inner dual is unchanged by adjoining zero, taking the convex-cone hull,
and closing it. -/
theorem innerDual_closure_hull_insert_zero (s : Set 𝓗) :
    innerDual (closure (ConvexCone.hull ℝ (Set.insert (0 : 𝓗) s) : Set 𝓗)) = innerDual s := by
  ext y
  rw [mem_innerDual, mem_innerDual]
  constructor
  · intro hy x hx
    exact hy (subset_closure (ConvexCone.subset_hull (Set.mem_insert_of_mem 0 hx)))
  · intro hy
    let φ : Module.Dual ℝ 𝓗 := -((innerₗ 𝓗).flip y)
    have hφ (x : 𝓗) : x ∈ nonposCone φ ↔ 0 ≤ ⟪x, y⟫_ℝ := by
      rw [mem_nonposCone_iff]
      change -⟪x, y⟫_ℝ ≤ 0 ↔ _
      exact neg_nonpos
    have hgen : Set.insert (0 : 𝓗) s ⊆ (nonposCone φ : Set 𝓗) := by
      intro x hx
      refine (hφ x).mpr ?_
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · simp
      · exact hy hx
    have hclosed : IsClosed (nonposCone φ : Set 𝓗) := by
      have hcont : Continuous fun x : 𝓗 => ⟪x, y⟫_ℝ :=
        continuous_id.inner continuous_const
      have hcarrier : (nonposCone φ : Set 𝓗) = (fun x : 𝓗 => ⟪x, y⟫_ℝ) ⁻¹' Set.Ici 0 :=
        Set.ext hφ
      rw [hcarrier]
      exact isClosed_Ici.preimage hcont
    exact fun x hx => (hφ x).mp
      (closure_minimal (ConvexCone.hull_le_iff.mpr hgen) hclosed hx)

/-- In a real Hilbert space, the double positive inner dual of any set is the closed
convex cone generated by the set and zero. -/
theorem innerDual_innerDual_eq_closure_hull_insert_zero (s : Set 𝓗) :
    (innerDual (innerDual s : Set 𝓗) : Set 𝓗) =
      closure (ConvexCone.hull ℝ (Set.insert (0 : 𝓗) s) : Set 𝓗) := by
  let hne : (Set.insert (0 : 𝓗) s).Nonempty := ⟨0, Set.mem_insert 0 s⟩
  let K := closedConvexConeHull (Set.insert (0 : 𝓗) s) hne
  have hK : (K : Set 𝓗) = closure (ConvexCone.hull ℝ (Set.insert (0 : 𝓗) s) : Set 𝓗) :=
    coe_closedConvexConeHull _ hne
  have hdual : innerDual (K : Set 𝓗) = innerDual s :=
    (congrArg innerDual hK).trans (innerDual_closure_hull_insert_zero s)
  rw [← hdual, innerDual_innerDual, hK]

end ProperCone

namespace ConvexCone

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- The double negative polar of a nonempty convex cone in a real Hilbert space is
the closure of its carrier. -/
theorem polarCone_polarCone_eq_closure (C : ConvexCone ℝ 𝓗)
    (hC : (C : Set 𝓗).Nonempty) :
    Set.polarCone (Set.polarCone (C : Set 𝓗)) = closure (C : Set 𝓗) := by
  have hhull : hull ℝ (C : Set 𝓗) = C :=
    le_antisymm (hull_min Set.Subset.rfl) subset_hull
  simpa only [hhull] using Set.polarCone_polarCone_eq_closure_cone_of_nonempty_convex hC C.convex

/-- A nonempty closed convex cone in a real Hilbert space agrees with its double negative polar. -/
theorem negativePolar_negativePolar_eq (C : ConvexCone ℝ 𝓗)
    (hC_nonempty : Set.Nonempty (C : Set 𝓗)) (hC_closed : IsClosed (C : Set 𝓗)) :
    (ProperCone.negativePolar (ProperCone.negativePolar (C : Set 𝓗) : Set 𝓗) : Set 𝓗) = C := by
  lift C to ProperCone ℝ 𝓗 using ⟨hC_nonempty, hC_closed⟩
  exact ProperCone.negativePolar_negativePolar_eq C

end ConvexCone
