/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import ReasLib.Analysis.Order.SignTransfer
import ReasLib.Data.Finset.RealGaps

/-! Extending ordered finite-sample comparisons of real polynomial signs. -/

public section

open Filter Set SignType

/-- A finite real sample is strictly enclosed by endpoints where two functions agree,
provided the functions agree eventually on both tails. -/
private lemma existsMatchingTailEndpoints {F G : ℝ → SignType} (S : Finset ℝ)
    (hL : ∀ᶠ x in atBot, F x = G x) (hR : ∀ᶠ x in atTop, F x = G x) :
    ∃ l u, l < u ∧ (S : Set ℝ) ⊆ Ioo l u ∧ F l = G l ∧ F u = G u := by
  -- Enclose the sample and zero strictly, while staying in the eventual tail sets.
  obtain ⟨a, ha⟩ := S.finite_toSet.bddBelow
  obtain ⟨b, hb⟩ := S.finite_toSet.bddAbove
  obtain ⟨l, hl, hle⟩ := (hL.and (eventually_lt_atBot (min a 0))).exists
  obtain ⟨u, hu, hue⟩ := (hR.and (eventually_gt_atTop (max b 0))).exists
  refine ⟨l, u, lt_trans (hle.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hue),
    ?_, hl, hu⟩
  exact fun x hx ↦ ⟨hle.trans_le ((min_le_left _ _).trans (ha hx)),
    ((hb hx).trans (le_max_left _ _)).trans_lt hue⟩

/-- An increasing map on a finite sample extends over
two endpoints that bound the sample and its image. -/
private lemma strictMonoOnInsertEndpoints {S : Finset ℝ} {f : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hS : (S : Set ℝ) ⊆ Ioo l u) (hIm : MapsTo f (↑S) (Ioo l u))
    (hf : StrictMonoOn f (↑S)) :
    StrictMonoOn (fun x ↦ if x = l ∨ x = u then x else f x) (insert l (insert u (↑S : Set ℝ))) := by
  classical
  -- The original points and their images lie strictly between the fixed endpoints.
  let extend (x : ℝ) := if x = l ∨ x = u then x else f x
  have hleft : extend l = l := ite_eq_left (Or.inl rfl)
  have hright : extend u = u := ite_eq_left (Or.inr rfl)
  have hmid (x : ℝ) (hx : x ∈ S) : extend x = f x :=
    ite_eq_right (not_or.mpr ⟨(hS hx).1.ne', (hS hx).2.ne⟩)
  change StrictMonoOn extend _
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff] at hx hy
  rcases hx with hx | hx | hx
  · subst x
    rcases hy with hy | hy | hy
    · subst y
      exact (lt_irrefl _ hxy).elim
    · subst y
      rwa [hleft, hright]
    · rw [hleft, hmid y hy]
      exact (hIm hy).1
  · subst x
    rcases hy with hy | hy | hy
    · subst y
      exact (lt_asymm hxy hlu).elim
    · subst y
      exact (lt_irrefl _ hxy).elim
    · exact (lt_asymm hxy (hS hy).2).elim
  · rcases hy with hy | hy | hy
    · subst y
      exact (lt_asymm hxy (hS hx).1).elim
    · subst y
      rw [hmid x hx, hright]
      exact (hIm hx).2
    · rw [hmid x hx, hmid y hy]
      exact hf hx hy hxy

namespace Polynomial

/-- The union of the real root sets of finitely many
nonzero polynomials is finite. -/
private lemma existsRootAnchors {ι : Type*} [Finite ι] (D : ι → ℝ[X])
    (hD : ∀ i, D i ≠ 0) : ∃ A : Finset ℝ, ∀ x, x ∈ A ↔ ∃ i, (D i).eval x = 0 := by
  -- Collect all roots once; the order argument need not distinguish their multiplicities.
  have hfinite := Set.finite_iUnion (fun i ↦ finite_setOfPred_isRoot (hD i))
  exact ⟨hfinite.toFinset, fun _ ↦ hfinite.mem_toFinset.trans Set.mem_iUnion⟩

/-- On root-free intervals, the common derivative sign
at one pair of sample points propagates to the full intervals. -/
private lemma orderedGapTransfer {p q : ℝ[X]} {a b c d t u : ℝ}
    (ht : t ∈ Ioo a b) (hu : u ∈ Ioo c d)
    (hp : ∀ x ∈ Ioo a b, p.derivative.eval x ≠ 0)
    (hq : ∀ x ∈ Ioo c d, q.derivative.eval x ≠ 0)
    (hs : sign (p.derivative.eval t) = sign (q.derivative.eval u))
    (hl : sign (p.eval a) = sign (q.eval c)) (hr : sign (p.eval b) = sign (q.eval d)) :
    ∃ k : ℝ → ℝ, StrictMonoOn k (Ioo a b) ∧ MapsTo k (Ioo a b) (Ioo c d) ∧
      ∀ x ∈ Ioo a b, sign (q.eval (k x)) = sign (p.eval x) := by
  -- Turn the sample signs into a shared strict direction, then resample the gap.
  refine Function.existsStrictMonoOnSignTransferOnIoo (ht.1.trans ht.2) (hu.1.trans hu.2)
    p.continuousOn q.continuousOn ?_ hl hr
  have hps (x : ℝ) (hx : x ∈ Ioo a b) :=
    isPreconnected_Ioo.sign_eq_of_continuousOn p.derivative.continuousOn hp hx ht
  have hqs (x : ℝ) (hx : x ∈ Ioo c d) :=
    (isPreconnected_Ioo.sign_eq_of_continuousOn q.derivative.continuousOn hq hx hu).trans hs.symm
  rcases lt_or_gt_of_ne (hp t ht) with hn | hp'
  · right
    refine ⟨strictAntiOn_of_deriv_neg (convex_Icc a b) p.continuousOn ?_,
      strictAntiOn_of_deriv_neg (convex_Icc c d) q.continuousOn ?_⟩
    · simpa only [interior_Icc, Polynomial.deriv] using fun x (hx : x ∈ Ioo a b) ↦
        sign_eq_neg_one_iff.mp ((hps x hx).trans (sign_neg hn))
    · simpa only [interior_Icc, Polynomial.deriv] using fun x (hx : x ∈ Ioo c d) ↦
        sign_eq_neg_one_iff.mp ((hqs x hx).trans (sign_neg hn))
  · left
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc a b) p.continuousOn ?_,
      strictMonoOn_of_deriv_pos (convex_Icc c d) q.continuousOn ?_⟩
    · simpa only [interior_Icc, Polynomial.deriv] using fun x (hx : x ∈ Ioo a b) ↦
        sign_eq_one_iff.mp ((hps x hx).trans (sign_pos hp'))
    · simpa only [interior_Icc, Polynomial.deriv] using fun x (hx : x ∈ Ioo c d) ↦
        sign_eq_one_iff.mp ((hqs x hx).trans (sign_pos hp'))

/-- An ordered sample comparison extends to an adjoined
polynomial when it matches the old roots and signs on the two tails. The
anchor family contains the derivatives and all nonconstant old columns. -/
lemma existsOrderedSampleTransferWithAdjoined {ι κ : Type*} [Finite κ]
    {P Q : ι → ℝ[X]} {D E : κ → ℝ[X]} {p q : ℝ[X]}
    (hnz : ∀ j, D j ≠ 0 ∧ E j ≠ 0)
    (hderiv : ∃ j, p.derivative = D j ∧ q.derivative = E j)
    (hold : ∀ i, ((P i).natDegree = 0 ∧ (Q i).natDegree = 0) ∨
      ∃ j, P i = D j ∧ Q i = E j)
    (hforward : ∀ S : Finset ℝ, ∃ f : ℝ → ℝ, StrictMonoOn f (↑S) ∧
      ∀ x ∈ S, (∀ j, sign ((D j).eval x) = sign ((E j).eval (f x))) ∧
        (∀ i, sign ((P i).eval x) = sign ((Q i).eval (f x))) ∧
        ((∃ j, (D j).eval x = 0) → sign (p.eval x) = sign (q.eval (f x))))
    (hback : ∀ S : Finset ℝ, ∃ f : ℝ → ℝ, StrictMonoOn f (↑S) ∧
      ∀ y ∈ S, ∀ j, sign ((E j).eval y) = sign ((D j).eval (f y)))
    (hl : ∀ᶠ x in atBot, sign (p.eval x) = sign (q.eval x))
    (hr : ∀ᶠ x in atTop, sign (p.eval x) = sign (q.eval x)) (S : Finset ℝ) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (↑S) ∧ ∀ x ∈ S,
      sign (p.eval x) = sign (q.eval (f x)) ∧
      ∀ i, sign ((P i).eval x) = sign ((Q i).eval (f x)) := by
  classical
  -- Use the anchor families’ roots as temporary anchors. The reverse comparison
  -- provides the cardinality bound needed to exhaust the target anchors.
  obtain ⟨A, hA⟩ := existsRootAnchors D (fun j ↦ (hnz j).1)
  obtain ⟨B, hB⟩ := existsRootAnchors E (fun j ↦ (hnz j).2)
  let T := A ∪ S
  have hAT : (A : Set ℝ) ⊆ (T : Set ℝ) := fun _ hx ↦ Finset.mem_union_left _ hx
  have hST : (S : Set ℝ) ⊆ (T : Set ℝ) := fun _ hx ↦ Finset.mem_union_right _ hx
  obtain ⟨g, hg, hsign⟩ := hforward T
  obtain ⟨g', hg', hsign'⟩ := hback B
  have hroot (x y : ℝ) (h : ∀ j, sign ((D j).eval x) = sign ((E j).eval y)) :
      x ∈ A ↔ y ∈ B := by
    rw [hA, hB]
    refine exists_congr fun j ↦ sign_eq_zero_iff.symm.trans ?_
    rw [h j, sign_eq_zero_iff]
  have hcard : B.card ≤ A.card := Finset.card_le_card_of_injOn g'
    (fun y hy ↦ (hroot (g' y) y (fun j ↦ (hsign' y hy j).symm)).mpr hy) hg'.injOn
  have honto := Finset.surjOn_of_injOn_of_card_le g
    (fun x hx ↦ (hroot x (g x) (hsign x (hAT hx)).1).mp hx) (hg.injOn.mono hAT) hcard
  -- Add shared artificial endpoints that lie past both samples and match in sign.
  obtain ⟨l, u, hlu, hBounds, hL, hU⟩ := existsMatchingTailEndpoints (T ∪ T.image g) hl hr
  have hT : (T : Set ℝ) ⊆ Ioo l u := fun _ hx ↦ hBounds (Finset.mem_union_left _ hx)
  have hIm : MapsTo g (T : Set ℝ) (Ioo l u) := fun _ hx ↦
    hBounds (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  let anchors := insert l (insert u A)
  let f (x : ℝ) := if x = l ∨ x = u then x else g x
  have hfs (x : ℝ) (hx : x ∈ T) : f x = g x :=
    ite_eq_right (not_or.mpr ⟨(hT hx).1.ne', (hT hx).2.ne⟩)
  have hf : StrictMonoOn f (anchors : Set ℝ) := by
    refine (strictMonoOnInsertEndpoints hlu hT hIm hg).mono ?_
    simpa only [anchors, Finset.coe_insert] using Set.insert_subset_insert
      (Set.insert_subset_insert hAT)
  have hAnchor (a : ℝ) (ha : a ∈ anchors) : sign (p.eval a) = sign (q.eval (f a)) := by
    simp only [anchors, Finset.mem_insert] at ha
    rcases ha with ha | ha | ha
    · subst a
      simpa only [f, ite_eq_left (Or.inl rfl : l = l ∨ l = u)] using hL
    · subst a
      simpa only [f, ite_eq_left (Or.inr rfl : u = l ∨ u = u)] using hU
    · rw [hfs a (hAT ha)]
      exact (hsign a (hAT ha)).2.2 ((hA a).mp ha)
  refine Finset.existsStrictMonoOnOfGapMaps (Finset.mem_insert_self _ _) ?_
    (fun _ hx ↦ hT (hST hx)) hf (P := fun x y ↦ sign (p.eval x) = sign (q.eval y) ∧
      ∀ i, sign ((P i).eval x) = sign ((Q i).eval y)) ?_ ?_
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact fun x hx ha ↦ ⟨hAnchor x ha, (hfs x (hST hx)).symm ▸ (hsign x (hST hx)).2.1⟩
  -- Resample each occupied gap. Its image contains no target root since every
  -- target root has a preimage anchor and the map is strictly ordered there.
  intro a ha b hb hab
  rintro ⟨t, htS, ht⟩
  have htT : t ∈ T := hST htS
  have ht' : g t ∈ Ioo (f a) (f b) := by
    have hMono := strictMonoOnInsertEndpoints hlu hT hIm hg
    have hmem : (anchors : Set ℝ) ⊆ insert l (insert u (↑T : Set ℝ)) := by
      simpa only [anchors, Finset.coe_insert] using Set.insert_subset_insert
        (Set.insert_subset_insert hAT)
    rw [← hfs t htT]
    exact ⟨hMono (hmem ha) (mem_insert_of_mem _ (mem_insert_of_mem _ htT)) ht.1,
      hMono (mem_insert_of_mem _ (mem_insert_of_mem _ htT)) (hmem hb) ht.2⟩
  have hFree (x : ℝ) (hx : x ∈ Ioo a b) (j : κ) : (D j).eval x ≠ 0 := fun hz ↦
    Set.disjoint_left.mp hab (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      ((hA x).mpr ⟨j, hz⟩)) : x ∈ anchors) hx
  have hFree' (y : ℝ) (hy : y ∈ Ioo (f a) (f b)) (j : κ) : (E j).eval y ≠ 0 := by
    intro hz
    obtain ⟨x, hxA, hxy⟩ := honto ((hB y).mpr ⟨j, hz⟩)
    have hx : x ∈ anchors := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxA)
    have he : f x = y := (hfs x (hAT hxA)).trans hxy
    rw [← he] at hy
    exact Set.disjoint_left.mp hab hx
      ⟨(hf.lt_iff_lt ha hx).mp hy.1, (hf.lt_iff_lt hx hb).mp hy.2⟩
  obtain ⟨j, hpj, hqj⟩ := hderiv
  obtain ⟨k, hk, hkmap, hks⟩ := orderedGapTransfer ht ht'
    (fun x hx ↦ hpj.symm ▸ hFree x hx j) (fun y hy ↦ hqj.symm ▸ hFree' y hy j)
    (hpj.symm ▸ hqj.symm ▸ (hsign t htT).1 j) (hAnchor a ha) (hAnchor b hb)
  refine ⟨k, hk, hkmap, fun x _ hx ↦ ⟨(hks x hx).symm, fun i ↦ ?_⟩⟩
  -- Old signs are constant in each matched gap, including constant columns.
  have hs := (hsign t htT).2.1 i
  rcases hold i with ⟨hp, hq⟩ | ⟨j, hp, hq⟩
  · rw [eq_C_of_natDegree_eq_zero hp, eq_C_of_natDegree_eq_zero hq, eval_C, eval_C] at hs ⊢
    exact hs
  · rw [hp, hq] at hs ⊢
    calc
      sign ((D j).eval x) = sign ((D j).eval t) :=
        isPreconnected_Ioo.sign_eq_of_continuousOn (D j).continuousOn
          (fun z hz ↦ hFree z hz j) hx ht
      _ = sign ((E j).eval (g t)) := hs
      _ = sign ((E j).eval (k x)) :=
        isPreconnected_Ioo.sign_eq_of_continuousOn (E j).continuousOn
          (fun z hz ↦ hFree' z hz j) ht' (hkmap hx)

end Polynomial
