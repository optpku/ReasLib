/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import ReasLib.Analysis.Polynomial.Sign
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import ReasLib.Topology.Order.Connected

/-! Sign comparison on cut cells and order isomorphisms obtained by inserting roots. -/

public section

namespace Polynomial

open Set (realGap isPreconnected_realGap)
open SignType (sign)

/-- An optional paired cut has a common
boundary sign if the cut signs and the tail signs match. -/
private lemma exists_pairedBoundarySign {ι : Type*} {left right : ι → ℝ} {p q : ℝ[X]}
    (hcut : ∀ i, sign (p.eval (left i)) = sign (q.eval (right i)))
    (tail : Filter ℝ) (k : Option ι)
    (hTail : ∃ s, HasBoundarySign p tail none s ∧ HasBoundarySign q tail none s) :
    ∃ s, HasBoundarySign p tail (k.map left) s ∧ HasBoundarySign q tail (k.map right) s := by
  -- When a cut index is present it, rather than the tail, supplies the sign.
  cases k with
  | none => exact hTail
  | some i => exact ⟨sign (p.eval (left i)), rfl, (hcut i).symm⟩

/-- In a pair of matching cut cells,
inserting a polynomial test realizes the same signs in both cells. -/
lemma exists_sameCutProfile_eval_sign {ι : Type*} [Fintype ι]
    {left right : ι → ℝ} {p q : ℝ[X]} {x y : ℝ}
    (horder : ∀ i j, left i < left j ↔ right i < right j)
    (hcut : ∀ i, sign (p.eval (left i)) = sign (q.eval (right i)))
    (hL : ∀ z, p.derivative.eval z = 0 → ∃ i, z = left i)
    (hR : ∀ z, q.derivative.eval z = 0 → ∃ i, z = right i)
    (hBot : ∃ s, HasBoundarySign p Filter.atBot none s ∧ HasBoundarySign q Filter.atBot none s)
    (hTop : ∃ s, HasBoundarySign p Filter.atTop none s ∧ HasBoundarySign q Filter.atTop none s)
    (hxy : sameCutProfile left right x y)
    (hderiv : sign (p.derivative.eval x) = sign (q.derivative.eval y)) :
    ∃ y', sameCutProfile left right x y' ∧ sign (p.eval x) = sign (q.eval y') := by
  classical
  by_cases h : ∃ i, x = left i
  · -- At a cut the endpoint sign is already available.
    obtain ⟨i, hx⟩ := h
    refine ⟨y, hxy, ?_⟩
    rw [hx, hxy.eq_cut hx]
    exact hcut i
  · -- Away from the cuts the two cells are gaps with common boundary signs.
    obtain ⟨lo, hi, hl, hr⟩ := exists_sameCutProfile_gaps horder hxy (fun i he ↦ h ⟨i, he⟩)
    obtain ⟨sl, hpl, hql⟩ := exists_pairedBoundarySign hcut Filter.atBot lo hBot
    obtain ⟨su, hpu, hqu⟩ := exists_pairedBoundarySign hcut Filter.atTop hi hTop
    have hx := (hl x).mp (fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    have hy := (hr y).mp (fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)
    have hnonzero {f : ℝ[X]} {cuts : ι → ℝ} {a : ℝ} {l u : Option ι}
        (hgap : ∀ z, sameCutProfile cuts cuts a z ↔ z ∈ realGap (l.map cuts) (u.map cuts))
        (hroot : ∀ z, f.eval z = 0 → ∃ i, z = cuts i) (ha : ∀ i, a ≠ cuts i) :
        ∀ z ∈ realGap (l.map cuts) (u.map cuts), f.eval z ≠ 0 := by
      intro z hz hzero
      obtain ⟨i, hi⟩ := hroot z hzero
      exact ha i (((hgap z).mpr hz).symm.eq_cut hi)
    have hnp := hnonzero hl hL (fun i he ↦ h ⟨i, he⟩)
    have hnq := hnonzero hr hR (fun i he ↦ h ⟨i, hxy.symm.eq_cut he⟩)
    have hsne : sign (p.derivative.eval x) ≠ 0 := (sign_eq_zero_iff.not.mpr (hnp x hx))
    -- Transfer the sign through the monotonicity gaps, keeping the old cut profile.
    obtain ⟨y', hy', hs⟩ := (exists_eval_sign_realGap_congr ⟨x, hx⟩ ⟨y, hy⟩
      hpl hpu hql hqu hsne
      (fun _ ht ↦ (isPreconnected_realGap _ _).sign_eq_of_continuousOn
        p.derivative.continuousOn hnp ht hx)
      (fun _ ht ↦ ((isPreconnected_realGap _ _).sign_eq_of_continuousOn
        q.derivative.continuousOn hnq ht hy).trans hderiv.symm) (sign (p.eval x))).mp ⟨x, hx, rfl⟩
    exact ⟨y', hxy.trans ((hr y').mpr hy'), hs.symm⟩

/-- A cut-profile cell is convex, including
the singleton cells at cuts. -/
lemma convex_cutCell {ι : Type*} (cuts : ι → ℝ) (anchor : ℝ) :
    Convex ℝ {z | sameCutProfile cuts cuts anchor z} := by
  -- A point between two cell members satisfies the same comparisons as both.
  refine convex_iff_ordConnected.mpr ⟨?_⟩
  intro a ha b hb z hz i
  rcases lt_trichotomy (cuts i) anchor with h | h | h
  · have hz' := ((ha i).1.mp h).trans_le hz.1
    exact ⟨iff_of_true h hz', iff_of_false h.not_gt hz'.not_gt⟩
  · have ha' := sameCutProfile.eq_cut ha h.symm
    have hb' := sameCutProfile.eq_cut hb h.symm
    have hz' : z = cuts i := le_antisymm (hb' ▸ hz.2) (ha' ▸ hz.1)
    rw [← h, hz']
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have hz' := hz.2.trans_lt ((hb i).2.mp h)
    exact ⟨iff_of_false h.not_gt hz'.not_gt, iff_of_true h hz'⟩

/-- A polynomial's sign is constant on a
cut-profile cell when all its roots are among the cuts. -/
lemma eval_sign_eq_of_sameCutProfile {ι : Type*} {cuts : ι → ℝ} {f : ℝ[X]} {x z : ℝ}
    (hroot : ∀ t, f.eval t = 0 → ∃ i, t = cuts i) (hxz : sameCutProfile cuts cuts x z) :
    sign (f.eval x) = sign (f.eval z) := by
  -- At a cut the cell is a singleton; otherwise continuity fixes the nonzero sign.
  by_cases h : ∃ i, x = cuts i
  · obtain ⟨i, hx⟩ := h
    rw [hx, hxz.eq_cut hx]
  · have hn : ∀ t ∈ {w | sameCutProfile cuts cuts x w}, f.eval t ≠ 0 := by
      intro t ht hzero
      obtain ⟨i, hi⟩ := hroot t hzero
      exact h ⟨i, (sameCutProfile.symm ht).eq_cut hi⟩
    exact (convex_cutCell cuts x).isPreconnected.sign_eq_of_continuousOn f.continuousOn hn
      (fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩) hxz

/-- Within a convex region of nonzero fixed
derivative sign, the sign at a point determines its order relative to a root. -/
private lemma orderOfRootOfDerivativeSign {f : ℝ[X]} {S : Set ℝ} (hS : Convex ℝ S)
    {orientation : SignType} (hne : orientation ≠ 0)
    (hf : ∀ z ∈ S, sign (f.derivative.eval z) = orientation)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hroot : f.eval a = 0) :
    (a < b ↔ sign (f.eval b) = orientation) ∧ (b < a ↔ sign (f.eval b) = -orientation) := by
  -- The derivative determines the direction of strict monotonicity throughout the cell.
  rcases SignType.trichotomy orientation with rfl | rfl | rfl
  · have hm := strictAntiOn_of_deriv_neg hS f.continuousOn fun z hz ↦
      f.deriv.symm ▸ sign_eq_neg_one_iff.mp (hf z (interior_subset hz))
    simp only [neg_neg, sign_eq_neg_one_iff, sign_eq_one_iff, ← hroot]
    exact ⟨(hm.lt_iff_gt hb ha).symm, (hm.lt_iff_gt ha hb).symm⟩
  · exact (hne rfl).elim
  · have hm := strictMonoOn_of_deriv_pos hS f.continuousOn fun z hz ↦
      f.deriv.symm ▸ sign_eq_one_iff.mp (hf z (interior_subset hz))
    simp only [sign_eq_one_iff, sign_eq_neg_one_iff, ← hroot]
    exact ⟨(hm.lt_iff_lt ha hb).symm, (hm.lt_iff_lt hb ha).symm⟩

/-- A pair of inserted roots cuts the two
sign-matched arrangements in the same order. -/
lemma sameCutProfile.orderOfInsertedRoot {ι : Type*} {left right : ι → ℝ} {p q : ℝ[X]}
    {x y x' y' : ℝ} (hxy : sameCutProfile left right x y) (hxy' : sameCutProfile left right x' y')
    (hL : ∀ z, p.derivative.eval z = 0 → ∃ i, z = left i)
    (hR : ∀ z, q.derivative.eval z = 0 → ∃ i, z = right i)
    (hp : p.eval x = 0) (hq : q.eval y = 0)
    (hderiv : sign (p.derivative.eval x) = sign (q.derivative.eval y))
    (hsign : sign (p.eval x') = sign (q.eval y')) :
    (x < x' ↔ y < y') ∧ (x' < x ↔ y' < y) := by
  by_cases hcell : sameCutProfile left left x x'
  · have hcellR := hxy.symm.trans (hcell.trans hxy')
    by_cases hcut : ∃ i, x = left i
    · -- If the common cell is a cut, each pair consists of identical points.
      obtain ⟨i, hx⟩ := hcut
      have hy := hxy.eq_cut hx
      simp only [(hcell.eq_cut hx).trans hx.symm, (hcellR.eq_cut hy).trans hy.symm,
        lt_self_iff_false, and_self]
    · -- Otherwise use the common derivative orientation and the matched sign at the second point.
      have hn : sign (p.derivative.eval x) ≠ 0 := by
        intro he
        exact hcut (hL x (sign_eq_zero_iff.mp he))
      have hpOrder := orderOfRootOfDerivativeSign (convex_cutCell left x) hn
        (fun _ hz ↦ (eval_sign_eq_of_sameCutProfile hL hz).symm)
        (fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩) hcell hp
      have hqOrder := orderOfRootOfDerivativeSign (convex_cutCell right y) hn
        (fun _ hz ↦ (eval_sign_eq_of_sameCutProfile hR hz).symm.trans hderiv.symm)
        (fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩) hcellR hq
      exact ⟨hpOrder.1.trans (hsign ▸ hqOrder.1.symm),
        hpOrder.2.trans (hsign ▸ hqOrder.2.symm)⟩
  · -- Distinct cells are ordered by an old cut, independently of the inserted sign.
    exact ⟨hxy.lt_iff_of_distinctCells hxy' hcell,
      hxy'.lt_iff_of_distinctCells hxy (fun h ↦ hcell h.symm)⟩

/-- A total relation that preserves cut
membership and comparisons at cuts induces an order isomorphism of the cuts. -/
private lemma exists_orderIso_of_cutRelation {left right : Set ℝ} {R : ℝ → ℝ → Prop}
    (hLeft : ∀ x, ∃ y, R x y) (hRight : ∀ y, ∃ x, R x y)
    (hmem : ∀ {x y}, R x y → (x ∈ left ↔ y ∈ right))
    (horder : ∀ {x y x' y'}, R x y → R x' y' → x ∈ left →
      (x < x' ↔ y < y') ∧ (x' < x ↔ y' < y)) :
    ∃ e : left ≃o right, ∀ c : left, R c (e c) := by
  -- Pick a mate at each left cut. Order comparison enforces uniqueness and surjectivity.
  choose mate hmate using hLeft
  let f (c : left) : right := ⟨mate c, (hmem (hmate c)).mp c.property⟩
  have hf (c : left) : R c (f c) := hmate c
  have hmono : StrictMono f := fun a b hab ↦ (horder (hf a) (hf b) a.property).1.mp hab
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := hRight b
    let c : left := ⟨a, (hmem ha).mpr b.property⟩
    obtain ⟨h₁, h₂⟩ := horder (hf c) ha c.property
    exact ⟨c, Subtype.ext (le_antisymm (le_of_not_gt fun h ↦ lt_irrefl _ (h₂.mpr h))
      (le_of_not_gt fun h ↦ lt_irrefl _ (h₁.mpr h)))⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hmono) hsurj, hf⟩

/-- For two finite real cut arrangements with matching orders, polynomial signs at
the cuts and on both tails, coverage of all derivative roots by the cuts, and
matching derivative signs at points with the same cut profile, adjoining the
polynomial roots gives order-isomorphic cut sets. The refined profiles agree
exactly when the old profiles and polynomial evaluation signs agree. -/
lemma exists_orderIso_insertRoots {ι : Type*} [Fintype ι] {left right : ι → ℝ} {p q : ℝ[X]}
    (horder : ∀ i j, left i < left j ↔ right i < right j)
    (hcut : ∀ i, sign (p.eval (left i)) = sign (q.eval (right i)))
    (hL : ∀ z, p.derivative.eval z = 0 → ∃ i, z = left i)
    (hR : ∀ z, q.derivative.eval z = 0 → ∃ i, z = right i)
    (hBot : ∃ s, HasBoundarySign p Filter.atBot none s ∧ HasBoundarySign q Filter.atBot none s)
    (hTop : ∃ s, HasBoundarySign p Filter.atTop none s ∧ HasBoundarySign q Filter.atTop none s)
    (hderiv : ∀ x y, sameCutProfile left right x y →
      sign (p.derivative.eval x) = sign (q.derivative.eval y)) :
    ∃ e : (Set.range left ∪ {x | p.IsRoot x} : Set ℝ) ≃o
        (Set.range right ∪ {y | q.IsRoot y} : Set ℝ),
      ∀ x y, sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) x y ↔
        sameCutProfile left right x y ∧ sign (p.eval x) = sign (q.eval y) := by
  -- Sign realization makes the refined relation total in both directions.
  let R x y := sameCutProfile left right x y ∧ sign (p.eval x) = sign (q.eval y)
  let A := Set.range left ∪ {x | p.IsRoot x}
  let B := Set.range right ∪ {y | q.IsRoot y}
  have hLeft (x : ℝ) : ∃ y, R x y := by
    obtain ⟨y, hxy⟩ := exists_sameCutProfile_right horder x
    exact exists_sameCutProfile_eval_sign horder hcut hL hR hBot hTop hxy (hderiv x y hxy)
  have hRight (y : ℝ) : ∃ x, R x y := by
    have hswap (i j : ι) := (horder i j).symm
    obtain ⟨x, hyx⟩ := exists_sameCutProfile_right hswap y
    obtain ⟨u, hyu, hsign⟩ := exists_sameCutProfile_eval_sign hswap (fun i ↦ (hcut i).symm)
      hR hL (hBot.imp fun _ h ↦ h.symm) (hTop.imp fun _ h ↦ h.symm) hyx (hderiv x y hyx.symm).symm
    exact ⟨u, hyu.symm, hsign.symm⟩
  have hmem {x y : ℝ} (h : R x y) : x ∈ A ↔ y ∈ B := by
    -- The old cuts correspond by their indices and the new cuts by sign zero.
    have hcuts : x ∈ Set.range left ↔ y ∈ Set.range right :=
      ⟨fun ⟨i, hi⟩ ↦ ⟨i, (h.1.eq_cut hi.symm).symm⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, (h.1.symm.eq_cut hi.symm).symm⟩⟩
    have hroots : p.IsRoot x ↔ q.IsRoot y := by
      rw [IsRoot.def, IsRoot.def, ← sign_eq_zero_iff (a := p.eval x),
        ← sign_eq_zero_iff (a := q.eval y), h.2]
    exact or_congr hcuts hroots
  have hcompare {x y x' y' : ℝ} (h : R x y) (h' : R x' y') (hx : x ∈ A) :
      (x < x' ↔ y < y') ∧ (x' < x ↔ y' < y) := by
    -- An old cut uses the profile directly; an inserted root uses monotonicity.
    rcases hx with ⟨i, hi⟩ | hp
    · have hy := h.1.eq_cut hi.symm
      rw [← hi, hy]
      exact h'.1 i
    · have hq : q.eval y = 0 := sign_eq_zero_iff.mp (h.2.symm.trans (sign_eq_zero_iff.mpr hp))
      exact h.1.orderOfInsertedRoot h'.1 hL hR hp hq (hderiv x y h.1) h'.2
  obtain ⟨e, he⟩ := exists_orderIso_of_cutRelation hLeft hRight hmem hcompare
  have impliesProfile {x y : ℝ} (h : R x y) :
      sameCutProfile Subtype.val (fun c ↦ (e c : ℝ)) x y :=
    fun c ↦ hcompare (he c) h c.property
  refine ⟨e, fun x y ↦ ⟨?_, impliesProfile⟩⟩
  intro hxy
  -- Within the refined right cell, both the old profile and the inserted sign are fixed.
  obtain ⟨z, hxz⟩ := hLeft x
  have hzy := (impliesProfile hxz).symm.trans hxy
  refine ⟨?_, hxz.2.trans (eval_sign_eq_of_sameCutProfile ?_ hzy)⟩
  · intro i
    let c : A := ⟨left i, Or.inl ⟨i, rfl⟩⟩
    have heq : (e c : ℝ) = right i := (he c).1.eq_cut rfl
    simpa only [heq, c] using hxy c
  · intro w hw
    let c : B := ⟨w, Or.inr hw⟩
    obtain ⟨a, ha⟩ := e.surjective c
    exact ⟨a, (congrArg Subtype.val ha).symm⟩

/-- A sign correspondence for a polynomial
test survives discarding cuts that are not needed to cover its roots. -/
lemma eval_sign_eq_of_restrictCuts {ι κ : Type*} [Fintype ι] {left right : ι → ℝ}
    (keep : κ → ι) {p q : ℝ[X]} (horder : ∀ i j, left i < left j ↔ right i < right j)
    (hkeep : q.natDegree = 0 ∨ ∀ z, q.eval z = 0 → ∃ k, z = right (keep k))
    (hsign : ∀ x y, sameCutProfile left right x y → sign (p.eval x) = sign (q.eval y))
    {x y : ℝ} (hxy : sameCutProfile (left ∘ keep) (right ∘ keep) x y) :
    sign (p.eval x) = sign (q.eval y) := by
  -- Use a full-profile mate, then move within its retained cell on the right.
  obtain ⟨w, hw⟩ := exists_sameCutProfile_right horder x
  refine (hsign x w hw).trans ?_
  rcases hkeep with hconstant | hroot
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hconstant
    rw [← hc, eval_C, eval_C]
  · have hrestricted : sameCutProfile (left ∘ keep) (right ∘ keep) x w := fun k ↦ hw (keep k)
    exact eval_sign_eq_of_sameCutProfile hroot (hrestricted.symm.trans hxy)

end Polynomial
