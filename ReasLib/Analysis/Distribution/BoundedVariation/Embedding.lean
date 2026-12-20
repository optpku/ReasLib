/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Distribution.BoundedVariation.Sobolev
public import ReasLib.MeasureTheory.Function.Lp
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Sobolev embeddings for functions of bounded variation

On bounded open Euclidean domains with bounded BV extension, the canonical
embeddings into Lᵖ up to the critical exponent preserve the underlying
almost-everywhere class. They give strong, critical weak, and one-dimensional
endpoint weak-* images of BV subsets. At strict subcritical exponents, the
embedding preserves the almost-everywhere class of differences.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}
variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

namespace BVCompactness

/-- On a bounded open domain of finite measure with bounded BV extension, the
L¹ representative of a BV function belongs to Lᵖ for every exponent between 1 and
the critical exponent in positive dimension. -/
theorem toLp_memLp
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d)
    (u : BV Ω) :
    MeasureTheory.MemLp u.toL1 p (domainMeasure Ω) := by
  by_cases h1 : d = 1
  · subst h1
    -- In dimension one, descend from the L∞ endpoint estimate.
    have hp_top : p ≤ (⊤ : ENNReal) := le_top
    exact (endpointExponentEstimate (Ω := Ω) hΩ u).mono_exponent hp_top
  · have h1d : 1 < d := lt_of_le_of_ne hd (by simpa [eq_comm] using h1)
    -- In higher dimensions, descend from the critical exponent estimate.
    exact (criticalExponentEstimate (d := d) (Ω := Ω) h1d hΩ u).mono_exponent hp

/-- The canonical embedding of BV into Lᵖ up to the critical exponent on a bounded
open domain of finite measure with bounded BV extension. Its underlying
almost-everywhere class is exactly the L¹ representative `u.toL1`. -/
def toLp
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d) :
    BV Ω → MeasureTheory.Lp ℝ p (domainMeasure Ω) :=
  fun u ↦ MeasureTheory.MemLp.toLp u.toL1 (toLp_memLp hd hΩ hp u)

/-- `BVCompactness.toLp` preserves the underlying almost-everywhere class. -/
@[simp] theorem toLp_toAEEqFun
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d)
    (u : BV Ω) :
    ((toLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u :
        MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
  apply MeasureTheory.AEEqFun.ext
  simpa [toLp] using MeasureTheory.MemLp.coeFn_toLp (toLp_memLp hd hΩ hp u)

/-- At an exponent up to the critical exponent, lifting the canonical L¹ image
of an Lᵖ point of bounded variation to BV and embedding back into Lᵖ recovers the point. -/
theorem toLp_ofLp_inclusion
    {p : ENNReal} [Fact (1 ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d)
    (f : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (hf : IsBV (Ω := Ω) (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f)) :
    toLp hd hΩ hp (BV.ofLp (Ω := Ω) (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out) f) hf) = f := by
  apply Subtype.ext
  rw [toLp_toAEEqFun, BV.ofLp_toL1]
  exact MeasureTheory.Lp.coe_inclusionContinuousLinear (domainMeasure Ω) (p' := 1)
    (show (1 : ENNReal) ≤ p from Fact.out) f

/-- The BV-to-Lᵖ embedding for exponents strictly below the critical exponent. -/
def toSubcriticalLp
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d) :
    BV Ω → MeasureTheory.Lp ℝ p (domainMeasure Ω) :=
  toLp (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp)

/-- `BVCompactness.toSubcriticalLp` preserves the underlying almost-everywhere
class. -/
@[simp] theorem toSubcriticalLp_toAEEqFun
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (u : BV Ω) :
    ((toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u :
        MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
  change
    ((toLp (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp) u :
        MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ)
  exact toLp_toAEEqFun (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp) u

/-- The image of a BV subset under the canonical embedding into Lᵖ. -/
@[expose] def lpImage
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d)
    (S : Set (BV Ω)) :
    Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)) :=
  toLp hd hΩ hp '' S

/-- The image under the canonical BV-to-Lᵖ embedding preserves set inclusion. -/
theorem lpImage_mono
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p ≤ criticalExponent d)
    {S T : Set (BV Ω)}
    (hST : S ⊆ T) :
    lpImage (d := d) (Ω := Ω) (p := p) hd hΩ hp S ⊆
      lpImage (d := d) (Ω := Ω) (p := p) hd hΩ hp T := by
  intro y hy
  -- Unpack the public image surface once, then push the source membership through `hST`.
  rcases hy with ⟨u, hu, rfl⟩
  exact ⟨u, hST hu, rfl⟩

/-- The image of a BV subset in Lᵖ for a strictly subcritical exponent. -/
@[expose] def subcriticalLpImage
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (S : Set (BV Ω)) :
    Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)) :=
  lpImage hd hΩ (le_of_lt hp) S

/-- The difference of two subcritical Lᵖ images represents the same almost-everywhere
class as the L¹ representative of the BV difference. -/
lemma toSubcriticalLp_sub_toAEEqFun
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (u v : BV Ω) :
    (((toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u -
        toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp v :
          MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ)) =
      (((u - v).toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
  -- Compare the two `AEEqFun` representatives pointwise almost everywhere.
  apply MeasureTheory.AEEqFun.ext
  filter_upwards with x
  -- The strict-subcritical packaging is transparent on the underlying `L¹(Ω)` representatives.
  simp [toSubcriticalLp_toAEEqFun, BV.toL1_sub]

/-- At a strictly subcritical exponent, the canonical BV-to-Lᵖ map agrees pointwise
with the strict subcritical embedding. -/
lemma toLp_eq_toSubcriticalLp
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (u : BV Ω) :
    toLp (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp) u =
      toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u := by
  apply Subtype.ext
  -- Both `Lp` points are represented by the same canonical `L¹` function.
  calc
    ((toLp (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp) u :
        MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
          exact toLp_toAEEqFun (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp) u
    _ =
      ((toSubcriticalLp (d := d) (Ω := Ω) (p := p) hd hΩ hp u :
          MeasureTheory.Lp ℝ p (domainMeasure Ω)) :
          (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
            exact (toSubcriticalLp_toAEEqFun (d := d) (Ω := Ω) (p := p) hd hΩ hp u).symm

/-- The strictly subcritical Lᵖ image of a BV subset is its set image under
the strictly subcritical embedding. -/
theorem subcriticalLpImage_eq_image
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    (S : Set (BV Ω)) :
    subcriticalLpImage hd hΩ hp S = toSubcriticalLp hd hΩ hp '' S := by
  rw [subcriticalLpImage, lpImage]
  exact Set.image_congr' (toLp_eq_toSubcriticalLp hd hΩ hp)

/-- The strictly subcritical Lᵖ image of a BV subset preserves set inclusion. -/
theorem subcriticalLpImage_mono
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    {p : ENNReal}
    [Fact (1 ≤ p)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp : p < criticalExponent d)
    {S T : Set (BV Ω)}
    (hST : S ⊆ T) :
    subcriticalLpImage (d := d) (Ω := Ω) (p := p) hd hΩ hp S ⊆
      subcriticalLpImage (d := d) (Ω := Ω) (p := p) hd hΩ hp T := by
  -- Reuse the canonical `lpImage` monotonicity theorem at the exposed strict-subcritical surface.
  simpa [subcriticalLpImage] using
    lpImage_mono (d := d) (Ω := Ω) (p := p) hd hΩ (le_of_lt hp) hST

/-- The critical `L^(criticalExponent d)(Ω)` space, with the positive-dimension
lower bound carried by the explicit proof `hd`. -/
abbrev criticalLpSpace
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure (domainMeasure U)]
    (hd : 1 ≤ d) :=
  let _ := hd
  MeasureTheory.Lp ℝ (criticalExponent d) (domainMeasure U)

/-- The critical `L^(criticalExponent d)(Ω)` space inherits the usual normed-group
structure from `Lᵖ(Ω)` once `hd : 1 ≤ d` is fixed. -/
instance instNormedAddCommGroupCriticalLpSpace
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure (domainMeasure U)]
    (hd : 1 ≤ d) :
    NormedAddCommGroup (criticalLpSpace U hd) :=
  MeasureTheory.Lp.instNormedAddCommGroup (hp := factOneLeCriticalExponent hd)

/-- The critical `L^(criticalExponent d)(Ω)` space inherits the usual normed-space
structure from `Lᵖ(Ω)` once `hd : 1 ≤ d` is fixed. -/
instance instNormedSpaceCriticalLpSpace
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [MeasureTheory.IsFiniteMeasure (domainMeasure U)]
    (hd : 1 ≤ d) :
    NormedSpace ℝ (criticalLpSpace U hd) :=
  @MeasureTheory.Lp.instNormedSpace (α := _) (E := ℝ) (m := _) (p := criticalExponent d)
    (μ := domainMeasure U) (𝕜 := ℝ) inferInstance inferInstance inferInstance
    (factOneLeCriticalExponent hd)

/-- The BV embedding into Lᵖ at the critical exponent in positive dimension. -/
def toCriticalLp
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω] :
    BV Ω → criticalLpSpace Ω hd :=
  @toLp d Ω inferInstance (criticalExponent d) (factOneLeCriticalExponent hd)
    hd hΩ inferInstance le_rfl

/-- `BVCompactness.toCriticalLp` preserves the underlying almost-everywhere
class. -/
@[simp] theorem toCriticalLp_toAEEqFun
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (u : BV Ω) :
    ((toCriticalLp (d := d) (Ω := Ω) hd hΩ u : criticalLpSpace Ω hd) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) := by
  change
    ((@toLp d Ω inferInstance (criticalExponent d) (factOneLeCriticalExponent hd)
        hd hΩ inferInstance le_rfl u :
        MeasureTheory.Lp ℝ (criticalExponent d) (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin d)) →ₘ[domainMeasure Ω] ℝ)
  exact @toLp_toAEEqFun d Ω inferInstance (criticalExponent d) (factOneLeCriticalExponent hd)
    hd hΩ inferInstance le_rfl u

/-- In dimension greater than one, the image of a BV subset under the critical
embedding into Lᵖ equipped with its weak topology. -/
@[expose] def criticalWeakImage
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω)) :
    Set (WeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d))) :=
  toWeakSpace ℝ (criticalLpSpace Ω (Nat.le_of_lt h1d)) ''
    (toCriticalLp (Nat.le_of_lt h1d) hΩ '' S)

/-- The image of a BV subset in the weak critical Lᵖ space preserves set inclusion. -/
theorem criticalWeakImage_mono
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (h1d : 1 < d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    {S T : Set (BV Ω)}
    (hST : S ⊆ T) :
    criticalWeakImage (d := d) (Ω := Ω) h1d hΩ S ⊆
      criticalWeakImage (d := d) (Ω := Ω) h1d hΩ T := by
  intro y hy
  -- Unpack the nested image definition once and reuse the same witness on the larger source set.
  rcases hy with ⟨z, hz, rfl⟩
  rcases hz with ⟨u, hu, rfl⟩
  exact ⟨toCriticalLp (d := d) (Ω := Ω) (Nat.le_of_lt h1d) hΩ u, ⟨u, hST hu, rfl⟩, rfl⟩

/-- The endpoint embedding of BV on an open subset of the Euclidean line into L∞. -/
def toEndpointLp
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω] :
    BV Ω → MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω) :=
  toLp (d := 1) (Ω := Ω) (p := ⊤) (show 1 ≤ (1 : ℕ) from le_rfl) hΩ
    (show (⊤ : ENNReal) ≤ criticalExponent 1 by rw [criticalExponent_one])

/-- `BVCompactness.toEndpointLp` preserves the underlying almost-everywhere
class. -/
@[simp] theorem toEndpointLp_toAEEqFun
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (u : BV Ω) :
    ((toEndpointLp (Ω := Ω) hΩ u : MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ) := by
  change
    ((toLp (d := 1) (Ω := Ω) (p := ⊤) (show 1 ≤ (1 : ℕ) from le_rfl) hΩ
        (show (⊤ : ENNReal) ≤ criticalExponent 1 by rw [criticalExponent_one]) u :
        MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ) =
      ((u.toL1 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
        (EuclideanSpace ℝ (Fin 1)) →ₘ[domainMeasure Ω] ℝ)
  exact
    toLp_toAEEqFun (d := 1) (Ω := Ω) (p := ⊤) (show 1 ≤ (1 : ℕ) from le_rfl) hΩ
      (show (⊤ : ENNReal) ≤ criticalExponent 1 by rw [criticalExponent_one]) u

/-- The canonical real L∞–L¹ pairing on a finite-measure open subset of the
Euclidean line, viewed as a map into the weak-* dual of L¹. -/
def endpointWeakStarOfLp
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (f : MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω)) :
    WeakDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :=
    StrongDual.toWeakDual
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (domainMeasure Ω) (⊤ : ENNReal) (1 : ENNReal)
        f)

/-- `endpointWeakStarOfLp` evaluates by the canonical `L∞`-`L¹` pairing. -/
@[simp] theorem endpointWeakStarOfLp_apply
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (u : MeasureTheory.Lp ℝ ⊤ (domainMeasure Ω))
    (f : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :
    endpointWeakStarOfLp u f =
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (domainMeasure Ω) (⊤ : ENNReal) (1 : ENNReal)
        u) f := by
  simp [endpointWeakStarOfLp]

/-- The image of a one-dimensional BV subset in the weak-* dual of L¹ via
the endpoint L∞ embedding and the canonical pairing. -/
@[expose] def endpointWeakStarImage
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    (S : Set (BV Ω)) :
    Set (WeakDual ℝ (MeasureTheory.Lp ℝ 1 (domainMeasure Ω))) :=
  endpointWeakStarOfLp '' (toEndpointLp hΩ '' S)

/-- The one-dimensional BV image in the weak-* dual of L¹ preserves set inclusion. -/
theorem endpointWeakStarImage_mono
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))))
    [HasBoundedBVExtension Ω]
    {S T : Set (BV Ω)}
    (hST : S ⊆ T) :
    endpointWeakStarImage (Ω := Ω) hΩ S ⊆ endpointWeakStarImage (Ω := Ω) hΩ T := by
  intro y hy
  -- The endpoint surface is another nested image, so the same witness transport closes it.
  rcases hy with ⟨z, hz, rfl⟩
  rcases hz with ⟨u, hu, rfl⟩
  exact ⟨toEndpointLp (Ω := Ω) hΩ u, ⟨u, hST hu, rfl⟩, rfl⟩

end BVCompactness

end VariationalRegularization
