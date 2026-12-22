/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ordered partitions in graph derivatives

The Faà di Bruno expansions of the center map and the fiber map separate the
atomic partition from the single block. Every other summand has an outer jet
and inner derivatives of order strictly below the differentiation order,
leaving one derivative available for each factor.
-/

public section

open scoped BigOperators NNReal Topology

namespace LocalInvariantGraph

namespace GraphIterateBounds

/-- An ordered partition has as many parts as
points exactly when it is the partition into singletons. -/
theorem orderedPartition_length_eq_iff_atomic {r : ℕ} (c : OrderedFinpartition r) :
    c.length = r ↔ c = OrderedFinpartition.atomic r := by
  constructor
  · intro hlength
    have hsum : ∑ j, c.partSize j = r := by
      have h := c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ))
      simpa using h
    have hparts : ∀ j, c.partSize j = 1 := by
      intro j
      have hle : ∀ k, 1 ≤ c.partSize k := fun k ↦ c.partSize_pos k
      by_contra hne
      have hlt : 1 < c.partSize j := lt_of_le_of_ne (hle j) (Ne.symm hne)
      have hgt : ∑ k, c.partSize k > ∑ _k : Fin c.length, (1 : ℕ) :=
        Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, hlength, hsum] at hgt
      exact (lt_irrefl r) hgt
    rcases c with ⟨length, partSize, hpos, emb, hmono, hpmono, hdisj, hcover⟩
    dsimp only at hlength hparts
    subst length
    obtain rfl : partSize = fun _ ↦ 1 := funext hparts
    have horder : StrictMono (fun j : Fin r ↦
        emb j ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩) := hpmono
    have hidentity : ∀ j : Fin r,
        emb j ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩ = j := by
      have hfun := le_antisymm horder.le_id horder.id_le
      exact congrFun hfun
    have hemb : ∀ (j : Fin r) (k : Fin 1), emb j k = j := by
      intro j k
      have hk : k = ⟨1 - 1, Nat.sub_one_lt_of_lt (hpos j)⟩ := Subsingleton.elim _ _
      rw [hk]
      exact hidentity j
    simpa [OrderedFinpartition.ext_iff, OrderedFinpartition.atomic, funext_iff,
      Fin.forall_fin_one] using hemb
  · intro h
    subst h
    rfl

/-- A continuous linear map commutes with
every available scalar iterated derivative of an arbitrary smooth curve. -/
theorem iteratedDeriv_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (f : ℝ → E) {r : ℕ} {u : ℝ} (hf : ContDiffAt ℝ r f u) :
    iteratedDeriv r (L ∘ f) u = L (iteratedDeriv r f u) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    ContinuousLinearMap.iteratedFDeriv_comp_left L hf le_rfl]
  rfl

end GraphIterateBounds

/-- If an ordered finpartition of `Fin m` has length different from one, every
part has size strictly less than `m`. -/
theorem orderedFinpartition_partSize_lt_of_length_ne_one
    {m : ℕ} (c : OrderedFinpartition m) (hlen : c.length ≠ 1) (j : Fin c.length) :
    c.partSize j < m := by
  have hlength : 1 < c.length := by
    have hjlt : j.val < c.length := j.isLt
    omega
  have hcard : 1 < Fintype.card (Fin c.length) := by
    simpa using hlength
  obtain ⟨k, hkj⟩ := Fintype.exists_ne_of_one_lt_card hcard j
  have hsum : ∑ i, c.partSize i = m := by
    have h : ∑ (i : Fin c.length), ∑ _r : Fin (c.partSize i), (1 : ℕ) =
        ∑ _i : Fin m, (1 : ℕ) :=
      c.sum_sigma_eq_sum (fun _ ↦ (1 : ℕ))
    simpa using h
  have hsum_erase :
      (∑ i ∈ Finset.univ.erase j, c.partSize i) + c.partSize j = m := by
    calc
      (∑ i ∈ Finset.univ.erase j, c.partSize i) + c.partSize j =
          ∑ i, c.partSize i := Finset.sum_erase_add _ _ (Finset.mem_univ j)
      _ = m := hsum
  have hk_mem : k ∈ Finset.univ.erase j := by
    rw [Finset.mem_erase]
    exact ⟨hkj, Finset.mem_univ k⟩
  have hk_le : c.partSize k ≤ ∑ i ∈ Finset.univ.erase j, c.partSize i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk_mem
  have hk_pos : 0 < c.partSize k := c.partSize_pos k
  omega

namespace Internal

/-- For `m ≥ 2` and an outer map and inner curve both of class `C^m`, a
Faà di Bruno summand of partition length neither `1` nor `m` is `C¹`. Excluding the atomic
partition leaves one derivative on the outer jet, and excluding the single block leaves one
derivative on every inner jet. -/
protected theorem orderedFinpartition_summand_contDiff_one
    {Z Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : Z → Y) (pairF : ℝ → Z) {m : ℕ} (hm : 2 ≤ m)
    (hg : ContDiff ℝ m g) (hpair : ContDiff ℝ m pairF)
    (c : OrderedFinpartition m) (hlenm : c.length ≠ m) (hlen1 : c.length ≠ 1) :
    ContDiff ℝ 1 (fun u ↦ iteratedFDeriv ℝ c.length g (pairF u)
      (fun j ↦ iteratedDeriv (c.partSize j) pairF u)) := by
  have hlength_lt : c.length < m := lt_of_le_of_ne c.length_le hlenm
  have houter_order_nat : 1 + c.length ≤ m := by
    omega
  have houter_order :
      (1 : WithTop ℕ∞) + (c.length : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast houter_order_nat
  have houter : ContDiff ℝ 1 (iteratedFDeriv ℝ c.length g) :=
    hg.iteratedFDeriv_right houter_order
  have hone_nat : 1 ≤ m := by
    omega
  have hone : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast hone_nat
  have hpair_one : ContDiff ℝ 1 pairF := hpair.of_le hone
  have hjet : ContDiff ℝ 1
      (fun u ↦ iteratedFDeriv ℝ c.length g (pairF u)) :=
    houter.comp hpair_one
  have hvec : ContDiff ℝ 1
      (fun u ↦ (fun j ↦ iteratedDeriv (c.partSize j) pairF u)) := by
    rw [contDiff_pi]
    intro j
    have hpart_lt : c.partSize j < m :=
      orderedFinpartition_partSize_lt_of_length_ne_one c hlen1 j
    have hpart_order_nat : c.partSize j + 1 ≤ m := by
      omega
    have hpart_order :
        ((c.partSize j + 1 : ℕ) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
      exact_mod_cast hpart_order_nat
    have hpair_succ : ContDiff ℝ (c.partSize j + 1 : ℕ) pairF :=
      hpair.of_le hpart_order
    exact (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hpair_succ).2
  have hevaluation : ContDiff ℝ 1
      (fun p : (Z [×c.length]→L[ℝ] Y) × (Fin c.length → Z) ↦ p.1 p.2) := by
    have heval : AnalyticOnNhd ℝ
        (fun p : (Z [×c.length]→L[ℝ] Y) × (Fin c.length → Z) ↦ p.1 p.2)
        (Set.univ : Set ((Z [×c.length]→L[ℝ] Y) × (Fin c.length → Z))) :=
      ContinuousLinearMap.analyticOnNhd_uncurry_of_multilinear
        (ContinuousLinearMap.id ℝ (Z [×c.length]→L[ℝ] Y))
        (s := Set.univ)
    exact heval.contDiff
  simpa only [Function.comp_def] using hevaluation.comp (hjet.prodMk hvec)

end Internal

end LocalInvariantGraph
