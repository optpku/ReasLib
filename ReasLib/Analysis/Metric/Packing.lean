/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhe Zhang, Jason D. Lee, Fanghui Liu

Metric interface for the packing argument adapted from
Yuanhe Zhang, Jason D. Lee and Fanghui Liu, SLT/CoveringNumber.lean,
commit d0f506f0a695018265dccb33bcb05e2f5ca1c876 (Apache-2.0).
The canonical predicates and cardinal invariants are owned by Mathlib.
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite maximal packings and internal covers

The data in this file are Mathlib's `Metric.IsSeparated`, `Metric.IsCover`, and
`Metric.maximalSeparatedSet`. Separation is strict (`ε < dist x y`); covers use
closed balls (`dist x y ≤ ε`). Radii are nonnegative reals. Cardinal invariants
remain Mathlib's `ℕ∞`; in particular `coveringNumber` is the **internal** covering
number, whereas the source's global `coveringNumber` is an external one.

No finite-dimensional or linear structure is needed. The same interface applies
to metric entropy, finite discretizations of compact spaces, and numerical nets.
-/

open Set
open scoped NNReal ENNReal

namespace Metric

variable {X : Type*}

section PseudoMetricSpace

variable [PseudoMetricSpace X] {s C : Set X} {ε : ℝ≥0}

/-- The strict distance convention for Mathlib separated sets. -/
lemma isSeparated_iff_pairwise_dist :
    IsSeparated (ε : ℝ≥0∞) C ↔ C.Pairwise (fun x y => (ε : ℝ) < dist x y) := by
  simp [IsSeparated, edist_dist]

/-- Closed-ball nets written with ordinary distance. Centers need not lie in the
covered set; that condition is supplied separately for internal covers. -/
lemma isCover_iff_forall_exists_dist :
    IsCover ε s C ↔ ∀ x ∈ s, ∃ y ∈ C, dist x y ≤ (ε : ℝ) := by
  rw [isCover_iff_subset_iUnion_closedBall]
  simp [Set.subset_def]

end PseudoMetricSpace

section PseudoEMetricSpace

variable [PseudoEMetricSpace X] {s : Set X} {ε : ℝ≥0}

/-- Total boundedness bounds the cardinalities of all strictly separated subsets.
The half-radius cover is used only to establish finiteness, not for the final
covering radius or the finite-dimensional constant. -/
lemma packingNumber_ne_top_of_totallyBounded (hε : ε ≠ 0) (hs : TotallyBounded s) :
    packingNumber ε s ≠ ⊤ := by
  obtain ⟨C, _, hC, hcover⟩ :=
    exists_finite_isCover_of_totallyBounded (ε := ε / 2) (by positivity) hs
  have hbound : packingNumber ε s ≤ C.encard := by
    calc
      packingNumber ε s = packingNumber (2 * (ε / 2)) s := by congr 1; ring
      _ ≤ externalCoveringNumber (ε / 2) s :=
        packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ C.encard := hcover.externalCoveringNumber_le_encard
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hC) hbound

/-- To bound the packing number it suffices to test finite families, even
before total boundedness is known. -/
theorem packingNumber_le_iff_finset_card_le {N : ℕ} :
    packingNumber ε s ≤ N ↔
      ∀ t : Finset X, (t : Set X) ⊆ s → IsSeparated ε (t : Set X) → t.card ≤ N := by
  classical
  constructor
  · intro h t ht hsep
    simpa using (hsep.encard_le_packingNumber ht).trans h
  · intro h
    refine iSup_le fun C => iSup_le fun hC => iSup_le fun hsep => ?_
    rw [← ENat.lt_natCast_add_one_iff, ← Nat.cast_succ]
    by_contra! hn
    obtain ⟨D, hDC, hcard⟩ := Set.exists_subset_encard_eq hn
    have hd := Set.finite_of_encard_eq_coe hcard
    have hsub : (hd.toFinset : Set X) ⊆ C := by simpa using hDC
    have hbound := h hd.toFinset (hsub.trans hC) (Set.Pairwise.mono hsub hsep)
    rw [hd.encard_eq_coe_toFinset_card] at hcard
    exact (Nat.not_succ_le_self N) ((ENat.natCast_inj.mp hcard).symm.le.trans hbound)

/-- Finiteness at every positive packing radius characterizes total boundedness. -/
theorem totallyBounded_iff_packingNumber_ne_top :
    TotallyBounded s ↔ ∀ ε : ℝ≥0, ε ≠ 0 → packingNumber ε s ≠ ⊤ := by
  refine ⟨fun hs _ hε => packingNumber_ne_top_of_totallyBounded hε hs, fun h => ?_⟩
  rw [EMetric.totallyBounded_iff]
  intro r hr
  obtain ⟨δ, hδ, hδr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  have ht := h δ (by exact_mod_cast hδ.ne')
  refine ⟨maximalSeparatedSet δ s, Set.encard_ne_top_iff.mp
    ((encard_maximalSeparatedSet ht).trans_ne ht), fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet ht hx
  exact mem_iUnion₂.mpr ⟨y, hy, hxy.trans_lt hδr⟩

theorem exists_pos_isSeparated_of_finite
    {X : Type*} [EMetricSpace X] {A : Set X} (hA : A.Finite) :
    ∃ r : ℝ≥0, 0 < r ∧ Metric.IsSeparated r A := by
  let P : Set (X × X) := {z ∈ A ×ˢ A | z.1 ≠ z.2}
  have hP : P.Finite := (hA.prod hA).subset fun _ hz => hz.1
  rcases P.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, ?_⟩
    intro x hx y hy hxy
    have hp : (x, y) ∈ P := ⟨⟨hx, hy⟩, hxy⟩
    rw [hemp] at hp
    exact hp.elim
  · obtain ⟨z, hz, hmin⟩ := Set.exists_min_image P (fun z => edist z.1 z.2) hP hne
    obtain ⟨r, hr, hrd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
      (edist_pos.mpr hz.2)
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    intro x hx y hy hxy
    exact hrd.trans_le (hmin (x, y) ⟨⟨hx, hy⟩, hxy⟩)

/-- Prescribe any separated set of centers in a totally bounded space.
Finiteness of both the prescribed centers and the extension follows from total boundedness. -/
theorem exists_finite_separated_cover_containing
    {X : Type*} [PseudoEMetricSpace X] {C A : Set X}
    (hC : TotallyBounded C) (hAC : A ⊆ C)
    {r : ℝ≥0} (hr : 0 < r) (hsep : Metric.IsSeparated r A) :
    ∃ S : Set X, A ⊆ S ∧ S ⊆ C ∧ S.Finite ∧
      Metric.IsSeparated r S ∧ Metric.IsCover r C S := by
  classical
  let D : Set X := {x ∈ C | ∀ y ∈ A, (r : ℝ≥0∞) < edist x y}
  have hDC : D ⊆ C := fun _ hx => hx.1
  have hpack := packingNumber_ne_top_of_totallyBounded hr.ne' (hC.subset hDC)
  let B : Set X := Metric.maximalSeparatedSet r D
  have hBD : B ⊆ D := Metric.maximalSeparatedSet_subset
  have hBfin : B.Finite := Set.encard_ne_top_iff.mp (by
    rw [show B = Metric.maximalSeparatedSet r D from rfl,
      Metric.encard_maximalSeparatedSet hpack]
    exact hpack)
  have hBsep : Metric.IsSeparated r B := Metric.isSeparated_maximalSeparatedSet
  have hBcover : Metric.IsCover r D B := Metric.isCover_maximalSeparatedSet hpack
  have hA := Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top
    (packingNumber_ne_top_of_totallyBounded hr.ne' hC) (hsep.encard_le_packingNumber hAC))
  refine ⟨A ∪ B, subset_union_left, union_subset hAC (hBD.trans hDC),
    hA.union hBfin, ?_, ?_⟩
  · change (A ∪ B).Pairwise (fun x y => (r : ℝ≥0∞) < edist x y)
    refine (Set.pairwise_union (s := A) (t := B)
      (r := fun x y => (r : ℝ≥0∞) < edist x y)).mpr ⟨hsep, hBsep, ?_⟩
    intro x hx y hy _
    have hxy := (hBD hy).2 x hx
    exact ⟨by simpa only [edist_comm] using hxy, hxy⟩
  · intro x hx
    by_cases hxD : x ∈ D
    · obtain ⟨y, hy, hdist⟩ := hBcover hxD
      exact ⟨y, Or.inr hy, hdist⟩
    · have hex : ∃ y ∈ A, edist x y ≤ r := by
        by_contra! h
        exact hxD ⟨hx, h⟩
      obtain ⟨y, hy, hdist⟩ := hex
      exact ⟨y, Or.inl hy, hdist⟩

theorem reflTransGen_edist_lt_of_isPreconnected_isCover
    {X : Type*} [PseudoEMetricSpace X] {C S : Set X}
    (hC : IsPreconnected C) (hSC : S ⊆ C) {r : ℝ≥0} (hr : 0 < r)
    (hcover : Metric.IsCover r C S) (a b : S) :
    Relation.ReflTransGen (fun p q : S => edist (p : X) q < (4 * r : ℝ≥0)) a b := by
  classical
  let R : S → S → Prop := fun p q => edist (p : X) q < (4 * r : ℝ≥0)
  let U : Set X := ⋃ p : S, ⋃ (_ : Relation.ReflTransGen R a p), Metric.eball p (2 * r : ℝ≥0)
  let V : Set X := ⋃ p : S, ⋃ (_ : ¬ Relation.ReflTransGen R a p), Metric.eball p (2 * r : ℝ≥0)
  have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_eball
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_eball
  have hc : C ⊆ U ∪ V := by
    intro x hx
    obtain ⟨p, hpS, hxp⟩ := hcover hx
    change edist x p ≤ (r : ℝ≥0∞) at hxp
    let q : S := ⟨p, hpS⟩
    have hball : x ∈ Metric.eball (q : X) (2 * r : ℝ≥0) := by
      change edist x p < (2 * r : ℝ≥0)
      have htwice : r < 2 * r := (lt_mul_iff_one_lt_left hr).mpr (by norm_num)
      exact hxp.trans_lt (by exact_mod_cast htwice)
    by_cases hq : Relation.ReflTransGen R a q
    · exact Or.inl (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hball⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hball⟩⟩)
  by_contra hab
  have ha : (C ∩ U).Nonempty := by
    refine ⟨a, hSC a.property, mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨.refl, ?_⟩⟩⟩
    exact Metric.mem_eball_self (by positivity)
  have hb : (C ∩ V).Nonempty := by
    refine ⟨b, hSC b.property, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩
    exact Metric.mem_eball_self (by positivity)
  obtain ⟨x, _, hxU, hxV⟩ := hC U V hU hV hc ha hb
  obtain ⟨p, hp⟩ := mem_iUnion.mp hxU
  obtain ⟨hpR, hxp⟩ := mem_iUnion.mp hp
  obtain ⟨q, hq⟩ := mem_iUnion.mp hxV
  obtain ⟨hqR, hxq⟩ := mem_iUnion.mp hq
  apply hqR
  apply hpR.tail
  change edist (p : X) q < (4 * r : ℝ≥0)
  have hpdist : edist x (p : X) < (2 * r : ℝ≥0) := hxp
  have hqdist : edist x (q : X) < (2 * r : ℝ≥0) := hxq
  calc
    edist (p : X) q ≤ edist (p : X) x + edist x q := edist_triangle _ _ _
    _ < (2 * r : ℝ≥0) + (2 * r : ℝ≥0) := by
      rw [edist_comm (p : X) x]
      exact ENNReal.add_lt_add hpdist hqdist
    _ = (4 * r : ℝ≥0) := by norm_cast; ring

/-- A totally bounded set has a finite maximum-cardinality separated subset which
is a closed-ball net, with centers in the original set. This is a finite view of
Mathlib's `maximalSeparatedSet`, not a second owner of maximal-packing data. -/
theorem exists_finset_isSeparated_isCover (hε : ε ≠ 0) (hs : TotallyBounded s) :
    ∃ t : Finset X, (t : Set X) ⊆ s ∧ IsSeparated (ε : ℝ≥0∞) (t : Set X) ∧
      IsCover ε s (t : Set X) ∧ (t.card : ℕ∞) = packingNumber ε s := by
  classical
  have htop := packingNumber_ne_top_of_totallyBounded hε hs
  have hfin : (maximalSeparatedSet ε s).Finite := by
    apply Set.encard_ne_top_iff.mp
    rw [encard_maximalSeparatedSet htop]
    exact htop
  refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa using (maximalSeparatedSet_subset (ε := ε) (A := s))
  · simpa using (isSeparated_maximalSeparatedSet (ε := ε) (A := s))
  · simpa using (isCover_maximalSeparatedSet htop)
  · rw [← hfin.encard_eq_coe_toFinset_card]
    exact encard_maximalSeparatedSet htop

end PseudoEMetricSpace

section PseudoMetricSpace

variable [PseudoMetricSpace X] {s C : Set X} {ε : ℝ≥0}

/-- Ordinary-distance form of the finite internal maximal-packing cover. -/
theorem exists_finset_pairwise_dist_cover (hε : ε ≠ 0) (hs : TotallyBounded s) :
    ∃ t : Finset X, (t : Set X) ⊆ s ∧
      (t : Set X).Pairwise (fun x y => (ε : ℝ) < dist x y) ∧
      (∀ x ∈ s, ∃ y ∈ t, dist x y ≤ (ε : ℝ)) := by
  obtain ⟨t, hsub, hsep, hcover, _⟩ := exists_finset_isSeparated_isCover hε hs
  exact ⟨t, hsub, isSeparated_iff_pairwise_dist.mp hsep,
    isCover_iff_forall_exists_dist.mp hcover⟩

theorem totallyBounded_of_finset_card_le
    (h : ∀ eps > 0, ∃ N : ℕ, ∀ A : Finset X,
      (A : Set X) ⊆ s → (A : Set X).Pairwise (fun x y => eps ≤ dist x y) → A.card ≤ N) :
    TotallyBounded s := by
  rw [totallyBounded_iff_packingNumber_ne_top]
  intro ε hε
  obtain ⟨N, hN⟩ := h ε (by exact_mod_cast pos_iff_ne_zero.mpr hε)
  refine ne_top_of_le_ne_top (ENat.natCast_ne_top N) (packingNumber_le_iff_finset_card_le.mpr ?_)
  intro t ht hsep
  exact hN t ht fun _ hx _ hy hne => (isSeparated_iff_pairwise_dist.mp hsep hx hy hne).le

theorem totallyBounded_univ_iff_finset_net {α : Type*} [PseudoMetricSpace α] :
    TotallyBounded (univ : Set α) ↔
      ∀ ε > 0, ∃ t : Finset α, ∀ x : α, ∃ y ∈ t, dist x y < ε := by
  constructor
  · intro h r hr
    obtain ⟨t, _, _, ht⟩ := exists_finset_pairwise_dist_cover (ε := ⟨r / 2, by positivity⟩)
      (ne_of_gt (show (0 : ℝ≥0) < ⟨r / 2, by positivity⟩ from half_pos hr)) h
    refine ⟨t, fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := ht x (mem_univ x)
    exact ⟨y, hy, hxy.trans_lt (half_lt_self hr)⟩
  · intro h
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨t, ht⟩ := h r hr
    refine ⟨t, t.finite_toSet, fun x _ => ?_⟩
    obtain ⟨y, hy, hxy⟩ := ht x
    exact mem_iUnion₂.mpr ⟨y, hy, hxy⟩

/-- Strict separation gives disjoint closed half-radius balls, without changing
strict separation into a non-strict inequality. -/
lemma IsSeparated.pairwiseDisjoint_closedBall_half (hsep : IsSeparated (ε : ℝ≥0∞) C) :
    C.PairwiseDisjoint (fun x => closedBall x ((ε : ℝ) / 2)) := by
  intro x hx y hy hxy
  apply closedBall_disjoint_closedBall
  have hdist := isSeparated_iff_pairwise_dist.mp hsep hx hy hxy
  linarith

end PseudoMetricSpace

end Metric

end
