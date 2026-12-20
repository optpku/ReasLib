/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.MeasurableFunction
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Extended-real Lebesgue measurable functions on Euclidean subsets

Strict superlevel sets characterize the predicate and give closure under countable
pointwise suprema and infima, including the tail operations used for sequence limits.
-/

public section

/-- Let `Ω ⊆ ℝ^n` be
Lebesgue measurable and let `f : Ω → EReal` (where `EReal = ℝ ∪ {+∞, -∞}`).
Then `f` is measurable if for every `a : ℝ`, the superlevel preimage
`{x ∈ Ω | f x ∈ (a, +∞]}` is Lebesgue measurable in `ℝ^n`. -/
@[expose] def IsLebesgueMeasurableExtendedRealFunction (n : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → EReal) : Prop :=
  MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
    ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' Set.Ioi (a : EReal)))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))

namespace IsLebesgueMeasurableExtendedRealFunction

/-- The strict superlevel preimage of a pointwise supremum has ambient image
equal to the union of the ambient images of the individual superlevel preimages. -/
private lemma image_preimage_iSup_Ioi
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (u : ι → Ω → EReal) (a : ℝ) :
    Subtype.val '' ((fun x : Ω => ⨆ i : ι, u i x) ⁻¹' Set.Ioi (a : EReal)) =
      ⋃ i : ι, Subtype.val '' ((u i) ⁻¹' Set.Ioi (a : EReal)) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨xΩ, hxSup, rfl⟩
    change (a : EReal) < ⨆ i : ι, u i xΩ at hxSup
    rcases (lt_iSup_iff.mp hxSup) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨xΩ, hi, rfl⟩⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases hxi with ⟨xΩ, hxi, rfl⟩
    refine ⟨xΩ, ?_, rfl⟩
    exact lt_of_lt_of_le hxi (le_iSup (fun j : ι => u j xΩ) i)

/-- The ambient image of a strict superlevel preimage of a pointwise infimum is
the union over larger rational thresholds of the ambient domain intersected with
the intersection of the corresponding superlevel images. -/
private lemma image_preimage_iInf_Ioi_rat
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (u : ι → Ω → EReal) (a : ℝ) :
    Subtype.val '' ((fun x : Ω => ⨅ i : ι, u i x) ⁻¹' Set.Ioi (a : EReal)) =
      ⋃ q : {q : ℚ // (a : EReal) < (((q : ℚ) : ℝ) : EReal)},
        (Ω ∩ ⋂ i : ι,
          Subtype.val '' ((u i) ⁻¹' Set.Ioi ((((q.1 : ℚ) : ℝ) : EReal)))) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨xΩ, hxInf, rfl⟩
    change (a : EReal) < ⨅ i : ι, u i xΩ at hxInf
    rcases EReal.exists_rat_btwn_of_lt hxInf with ⟨q, haq, hqInf⟩
    refine Set.mem_iUnion.mpr ?_
    refine ⟨⟨q, haq⟩, ?_⟩
    refine ⟨xΩ.2, ?_⟩
    refine Set.mem_iInter.mpr ?_
    intro i
    have hqi : (((q : ℚ) : ℝ) : EReal) < u i xΩ :=
      lt_of_lt_of_le hqInf (iInf_le (fun j : ι => u j xΩ) i)
    exact ⟨xΩ, hqi, rfl⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨q, hxq⟩
    rcases hxq with ⟨hxΩ, hxInter⟩
    let xΩ : Ω := ⟨x, hxΩ⟩
    have hqle : ((((q.1 : ℚ) : ℝ) : EReal)) ≤ ⨅ i : ι, u i xΩ := by
      refine le_iInf ?_
      intro i
      have hxi :
          x ∈ Subtype.val '' ((u i) ⁻¹' Set.Ioi ((((q.1 : ℚ) : ℝ) : EReal))) :=
        (Set.mem_iInter.mp hxInter) i
      rcases hxi with ⟨y, hy, hyEq⟩
      have hyEq' : y = xΩ := by
        apply Subtype.ext
        calc
          (y : EuclideanSpace ℝ (Fin n)) = x := hyEq
          _ = xΩ := rfl
      have hy' : ((((q.1 : ℚ) : ℝ) : EReal)) < u i xΩ := by
        simpa [hyEq'] using hy
      exact hy'.le
    refine ⟨xΩ, ?_, rfl⟩
    exact lt_of_lt_of_le q.2 hqle

/-- On a null-measurable Euclidean subset, a countable pointwise supremum of
extended-real functions with null-measurable strict superlevel sets is Lebesgue measurable. -/
theorem iSup_of_superlevel
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (u : ι → Ω → EReal)
    (hIoi : ∀ i : ι, ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' ((u i) ⁻¹' Set.Ioi (a : EReal)))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨆ i : ι, u i x) := by
  refine ⟨hΩ, ?_⟩
  intro a
  rw [image_preimage_iSup_Ioi (u := u) (a := a)]
  exact MeasureTheory.NullMeasurableSet.iUnion (fun i => hIoi i a)

/-- On a null-measurable Euclidean subset, a countable pointwise infimum of
extended-real functions with null-measurable strict superlevel sets is Lebesgue measurable. -/
theorem iInf_of_superlevel
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ι : Type*} [Countable ι]
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (u : ι → Ω → EReal)
    (hIoi : ∀ i : ι, ∀ a : ℝ,
      MeasureTheory.NullMeasurableSet (Subtype.val '' ((u i) ⁻¹' Set.Ioi (a : EReal)))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨅ i : ι, u i x) := by
  refine ⟨hΩ, ?_⟩
  intro a
  rw [image_preimage_iInf_Ioi_rat (u := u) (a := a)]
  refine MeasureTheory.NullMeasurableSet.iUnion ?_
  intro q
  have hInter :
      MeasureTheory.NullMeasurableSet
        (⋂ i : ι, Subtype.val '' ((u i) ⁻¹' Set.Ioi ((((q.1 : ℚ) : ℝ) : EReal))))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
    refine MeasureTheory.NullMeasurableSet.iInter ?_
    intro i
    simpa using hIoi i (q.1 : ℚ)
  exact hΩ.inter hInter

/-- For a sequence of Lebesgue measurable extended-real functions on a Euclidean subset,
the pointwise supremum, infimum, limit superior, and limit inferior are Lebesgue measurable.
Every pointwise limit of the sequence is also Lebesgue measurable. -/
theorem iSup_iInf_limsup_liminf
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℕ → Ω → EReal}
    (hf : ∀ k : ℕ, IsLebesgueMeasurableExtendedRealFunction n Ω (f k)) :
    IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨆ k : ℕ, f k x) ∧
      IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨅ k : ℕ, f k x) ∧
      IsLebesgueMeasurableExtendedRealFunction n Ω
        (fun x => ⨅ N : ℕ, ⨆ k : {m : ℕ // N ≤ m}, f k.1 x) ∧
      IsLebesgueMeasurableExtendedRealFunction n Ω
        (fun x => ⨆ N : ℕ, ⨅ k : {m : ℕ // N ≤ m}, f k.1 x) ∧
      ∀ g : Ω → EReal,
        (∀ x : Ω, Filter.Tendsto (fun k : ℕ => f k x) Filter.atTop (nhds (g x))) →
          IsLebesgueMeasurableExtendedRealFunction n Ω g := by
  have hΩ :
      MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
    (hf 0).1
  have hSup :
      IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨆ k : ℕ, f k x) :=
    iSup_of_superlevel
      (hΩ := hΩ) (u := f) (hIoi := fun k a => (hf k).2 a)
  have hInf :
      IsLebesgueMeasurableExtendedRealFunction n Ω (fun x => ⨅ k : ℕ, f k x) :=
    iInf_of_superlevel
      (hΩ := hΩ) (u := f) (hIoi := fun k a => (hf k).2 a)
  have hTailSup :
      ∀ N : ℕ,
        IsLebesgueMeasurableExtendedRealFunction n Ω
          (fun x => ⨆ k : {m : ℕ // N ≤ m}, f k.1 x) := by
    intro N
    exact iSup_of_superlevel
      (hΩ := hΩ) (u := fun k : {m : ℕ // N ≤ m} => f k.1)
      (hIoi := fun k a => (hf k.1).2 a)
  have hTailInf :
      ∀ N : ℕ,
        IsLebesgueMeasurableExtendedRealFunction n Ω
          (fun x => ⨅ k : {m : ℕ // N ≤ m}, f k.1 x) := by
    intro N
    exact iInf_of_superlevel
      (hΩ := hΩ) (u := fun k : {m : ℕ // N ≤ m} => f k.1)
      (hIoi := fun k a => (hf k.1).2 a)
  have hLimsup :
      IsLebesgueMeasurableExtendedRealFunction n Ω
        (fun x => ⨅ N : ℕ, ⨆ k : {m : ℕ // N ≤ m}, f k.1 x) :=
    iInf_of_superlevel
      (hΩ := hΩ)
      (u := fun N : ℕ => fun x : Ω => ⨆ k : {m : ℕ // N ≤ m}, f k.1 x)
      (hIoi := fun N a => (hTailSup N).2 a)
  have hLiminf :
      IsLebesgueMeasurableExtendedRealFunction n Ω
        (fun x => ⨆ N : ℕ, ⨅ k : {m : ℕ // N ≤ m}, f k.1 x) :=
    iSup_of_superlevel
      (hΩ := hΩ)
      (u := fun N : ℕ => fun x : Ω => ⨅ k : {m : ℕ // N ≤ m}, f k.1 x)
      (hIoi := fun N a => (hTailInf N).2 a)
  refine ⟨hSup, hInf, hLimsup, hLiminf, ?_⟩
  intro g hlim
  have hEq :
      g = (fun x => ⨅ N : ℕ, ⨆ k : {m : ℕ // N ≤ m}, f k.1 x) := by
    funext x
    have hLimsupEq : Filter.limsup (fun k : ℕ => f k x) Filter.atTop = g x :=
      (hlim x).limsup_eq
    calc
      g x = Filter.limsup (fun k : ℕ => f k x) Filter.atTop := by
        exact hLimsupEq.symm
      _ = ⨅ N : ℕ, ⨆ k : {m : ℕ // N ≤ m}, f k.1 x := by
        simpa only [iSup_subtype] using
          (Filter.limsup_eq_iInf_iSup_of_nat (u := fun k : ℕ => f k x))
  simpa [hEq] using hLimsup

end IsLebesgueMeasurableExtendedRealFunction
