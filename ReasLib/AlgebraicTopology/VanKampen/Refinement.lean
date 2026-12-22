/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.VanKampen.SubdivisionMorphism

/-!
# Refining a subordinate path subdivision

Inserting a breakpoint preserves the composite of the local morphisms.
Iterating this operation gives a refinement containing any prescribed finite
set of breakpoints. The cutpoints of a second subdivision partition the
refined intervals into blocks that inherit its cover labels.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits
open Path.Homotopic.Quotient
open TopologicalSpace.Opens
open unitInterval
open scoped FundamentalGroupoid

noncomputable section

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

/-- Inserting a breakpoint into the subdivision interval indexed by `j`
creates a refined point tuple by placing the new breakpoint immediately after the original left
endpoint of that interval. -/
abbrev insert_subdivision_points
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin (n + 1)) (c : I) :
    Fin (n + 3) → I :=
  j.succ.castSucc.insertNth c t

/-- The refined label tuple duplicates the label of the split interval on
the two pieces created by inserting the breakpoint. -/
abbrev insert_subdivision_labels
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) (j : Fin (n + 1)) :
    Fin (n + 2) → TopologicalSpace.IsOpenCover.Index O :=
  j.succ.insertNth (u j) u

/-- The inserted breakpoint occupies the new point slot immediately after
the left endpoint of the split interval. -/
@[simp] theorem insert_subdivision_points_inserted
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin (n + 1)) (c : I) :
    insert_subdivision_points t j c j.succ.castSucc = c := by
  -- This is the defining property of `Fin.insertNth` at the inserted coordinate.
  simp [insert_subdivision_points]

/-- The right endpoint of the newly created right-hand interval is the
original right endpoint of the split interval. -/
@[simp] theorem insert_subdivision_points_right_endpoint
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin (n + 1)) (c : I) :
    insert_subdivision_points t j c j.succ.succ = t j.succ := by
  -- Evaluate `insertNth` one position above the inserted breakpoint.
  rw [insert_subdivision_points]
  have h : j.succ.castSucc < j.succ.succ := by
    simp
  rw [Fin.insertNth_apply_above h]
  simp

/-- The inserted label entry is the original label of the interval being
split. -/
@[simp] theorem insert_subdivision_labels_inserted
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) (j : Fin (n + 1)) :
    insert_subdivision_labels u j j.succ = u j := by
  -- The duplicated label sits exactly at the new interval index introduced by the insertion.
  simp [insert_subdivision_labels]

/-- For every original interval, the left endpoint of the corresponding
refined interval obtained from `j.succ.succAbove` is still the original left endpoint. -/
theorem insert_subdivision_points_unchanged_castSucc
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin (n + 1)) (c : I) (m : Fin (n + 1)) :
    insert_subdivision_points t j c (j.succ.succAbove m).castSucc = t m.castSucc := by
  -- Move the refined index into the exact `succAbove` form on which `insertNth` computes by
  -- definition, then read off the unchanged original entry.
  rw [insert_subdivision_points]
  rw [← Fin.castSucc_succAbove_castSucc (i := j.succ) (j := m)]
  simp

/-- The left split interval created by breakpoint insertion ends at the
newly inserted breakpoint. -/
@[simp] theorem insert_subdivision_points_split_left_succ
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin (n + 1)) (c : I) :
    insert_subdivision_points t j c (j.succ.succAbove j).succ = c := by
  -- The refined interval indexed by `j.succ.succAbove j` is the left half of the split original
  -- interval, so its right endpoint is exactly the inserted breakpoint.
  rw [Fin.succAbove_succ_self, ← Fin.castSucc_succ]
  simp [insert_subdivision_points]

/-- Away from the split interval itself, the right endpoint of the
refined interval corresponding to `m` is the original right endpoint. -/
theorem insert_subdivision_points_unchanged_succ
    {n : ℕ} (t : Fin (n + 2) → I) (j m : Fin (n + 1)) (c : I) (hm : m ≠ j) :
    insert_subdivision_points t j c (j.succ.succAbove m).succ = t m.succ := by
  -- Separate the cases where the unchanged interval lies before or after the split interval, and
  -- in each case evaluate the tuple insertion with the corresponding `below`/`above` rule.
  rcases lt_or_gt_of_ne hm with hmj | hjm
  · have hleft : j.succ.succAbove m = m.castSucc := by
      simpa using (Fin.succAbove_of_castSucc_lt j.succ m (by simpa using hmj.le))
    rw [hleft, ← Fin.castSucc_succ, insert_subdivision_points]
    have hlt : m.succ.castSucc < j.succ.castSucc := by
      simpa using (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hmj))
    rw [Fin.insertNth_apply_below hlt]
    simpa [Fin.castSucc_succ] using
      congrArg t (Fin.castPred_castSucc (i := m.succ) (h' := Fin.castSucc_ne_last _))
  · have hleft : j.succ.succAbove m = m.succ := by
      simpa using
        (Fin.succAbove_of_le_castSucc j.succ m (by simpa using (Fin.succ_le_castSucc_iff.mpr hjm)))
    rw [hleft, insert_subdivision_points]
    have hgt : j.succ.castSucc < m.succ.succ := by
      simpa using
        (Fin.castSucc_lt_succ_iff.mpr (show j.succ ≤ m.succ by simpa using hjm.le))
    rw [Fin.insertNth_apply_above hgt]
    simp

/-- The duplicated-label refinement agrees with the original labels on
every interval index coming from `j.succ.succAbove`. -/
theorem insert_subdivision_labels_unchanged
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) (j m : Fin (n + 1)) :
    insert_subdivision_labels u j (j.succ.succAbove m) = u m := by
  -- Composing `insertNth` with `succAbove` removes the inserted duplicate label and recovers the
  -- original tuple.
  change ((j.succ.insertNth (u j) u) ∘ j.succ.succAbove) m = u m
  simp

/-- Inserting a breakpoint inside a monotone subdivision preserves
monotonicity of the breakpoint tuple. -/
theorem insert_subdivision_points_monotone
    {n : ℕ}
    {t : Fin (n + 2) → I}
    (ht : Monotone t)
    (j : Fin (n + 1))
    (c : I)
    (hac : t j.castSucc ≤ c)
    (hcb : c ≤ t j.succ) :
    Monotone (insert_subdivision_points t j c) := by
  -- Check the adjacent inequalities in the refined tuple; away from the inserted breakpoint the
  -- tuple is unchanged, while the two new adjacent pairs are controlled by `hac` and `hcb`.
  refine Fin.monotone_iff_le_succ.2 ?_
  intro k
  cases k using Fin.succAboveCases j.succ with
  | x =>
      have hinserted :
          insert_subdivision_points t j c j.castSucc.succ = c := by
        simpa [Fin.succAbove_succ_self] using insert_subdivision_points_split_left_succ t j c
      simpa [hinserted] using hcb
  | p m =>
      by_cases hm : m = j
      · subst m
        have hleft_endpoint :
            insert_subdivision_points t j c j.castSucc.castSucc = t j.castSucc := by
          simpa [Fin.succAbove_succ_self] using
            insert_subdivision_points_unchanged_castSucc t j c j
        have hright_endpoint :
            insert_subdivision_points t j c j.castSucc.succ = c := by
          simpa [Fin.succAbove_succ_self] using
            insert_subdivision_points_split_left_succ t j c
        simpa [Fin.succAbove_succ_self, hleft_endpoint, hright_endpoint] using hac
      · simpa [insert_subdivision_points_unchanged_castSucc,
          insert_subdivision_points_unchanged_succ, hm] using
          (Fin.monotone_iff_le_succ.1 ht m)

/-- Inserting a breakpoint does not change the initial endpoint of the
breakpoint tuple. -/
@[simp] theorem insert_subdivision_points_zero
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (j : Fin (n + 1))
    (c : I) :
    insert_subdivision_points t j c 0 = t 0 := by
  -- The inserted breakpoint is always placed strictly after the initial point.
  have hlt : (0 : Fin (n + 3)) < j.castSucc.succ := by
    exact Fin.pos_iff_ne_zero.2 (by simp)
  simpa [insert_subdivision_points] using
    (@Fin.insertNth_apply_below
      (n := n + 2)
      (α := fun _ : Fin (n + 3) ↦ I)
      (i := j.castSucc.succ)
      (j := 0)
      hlt
      c
      t)

/-- Inserting a breakpoint does not change the terminal endpoint of the
breakpoint tuple. -/
@[simp] theorem insert_subdivision_points_last_unchanged
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (j : Fin (n + 1))
    (c : I) :
    insert_subdivision_points t j c (Fin.last (n + 2)) = t (Fin.last (n + 1)) := by
  -- The inserted breakpoint sits before the terminal endpoint, so the last point is inherited
  -- unchanged from the original tuple.
  have hlast : j.succ.castSucc.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) :=
    Fin.succAbove_ne_last_last (a := j.succ.castSucc) (h := Fin.castSucc_ne_last _)
  rw [insert_subdivision_points, ← hlast]
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 3) ↦ I) (i := j.succ.castSucc) (x := c) (p := t)
    (j := Fin.last (n + 1))

/-- Away from the inserted coordinate, the refined breakpoint tuple
agrees with the original tuple after transporting old indices through `succAbove`. -/
theorem insert_subdivision_points_succAbove
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin (n + 1)) (c : I) (k : Fin (n + 2)) :
    insert_subdivision_points t j c (j.succ.castSucc.succAbove k) = t k := by
  -- This is the defining computation rule for `insertNth` on the old coordinates.
  rw [insert_subdivision_points]
  simp

/-- Inserting a breakpoint inside one subordinate interval preserves the
subordinate-cover property for the whole refined subdivision. -/
theorem insert_subdivision_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin (n + 1))
    (c : I)
    (hac : t j.castSucc ≤ c)
    (hcb : c ≤ t j.succ) :
    ∀ k : Fin (n + 2),
      Set.range
          (γ.subpath
            ((insert_subdivision_points t j c) k.castSucc)
            ((insert_subdivision_points t j c) k.succ)) ⊆
        O ((insert_subdivision_labels u j) k) := by
  intro k
  -- Split the refined interval index into the newly created right split piece and the family of
  -- intervals transported from the original subdivision.
  cases k using Fin.succAboveCases j.succ with
  | x =>
      -- The freshly inserted right split piece is the right half of the original `j`-interval.
      have hright :
          Set.range (γ.subpath c (t j.succ)) ⊆ O (u j) :=
        subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu j)
      rw [insert_subdivision_points_inserted, insert_subdivision_points_right_endpoint,
        insert_subdivision_labels_inserted]
      exact hright
  | p m =>
      by_cases hm : m = j
      · -- The transported interval with `m = j` is the left half of the split original interval.
        subst m
        have hleft :
            Set.range (γ.subpath (t j.castSucc) c) ⊆ O (u j) :=
          subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu j)
        have hleft_endpoint :
            insert_subdivision_points t j c j.castSucc.castSucc = t j.castSucc := by
          simpa [Fin.succAbove_succ_self] using
            insert_subdivision_points_unchanged_castSucc t j c j
        have hright_endpoint :
            insert_subdivision_points t j c j.castSucc.succ = c := by
          simpa [Fin.succAbove_succ_self] using insert_subdivision_points_split_left_succ t j c
        have hlabel : insert_subdivision_labels u j j.castSucc = u j := by
          simpa [Fin.succAbove_succ_self] using insert_subdivision_labels_unchanged u j j
        simpa [Fin.succAbove_succ_self, hleft_endpoint, hright_endpoint, hlabel] using hleft
      · -- Every other transported interval is literally unchanged after the insertion.
        simpa [insert_subdivision_points_unchanged_castSucc,
          insert_subdivision_points_unchanged_succ, insert_subdivision_labels_unchanged, hm] using
          hu m

/-- If the inserted breakpoint is not in the terminal interval, removing
the unchanged final point from the refined tuple gives the refinement of the original prefix tuple.
-/
private theorem insert_subdivision_points_castSucc_prefix
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin n) (c : I) :
    (fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc) =
      j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc) := by
  -- Split the refined prefix at the inserted coordinate and compare the remaining entries by
  -- commuting `castSucc` with `succAbove`.
  funext k
  cases k using Fin.succAboveCases j.succ.castSucc with
  | x =>
      simp [insert_subdivision_points]
  | p m =>
      rw [← Fin.castSucc_succAbove_castSucc]
      simp [insert_subdivision_points]

/-- If the split interval is not terminal, removing the unchanged final
label from the refined label tuple gives the corresponding refinement of the original prefix labels.
-/
private theorem insert_subdivision_labels_castSucc_prefix
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) (j : Fin n) :
    (fun k : Fin (n + 1) ↦ insert_subdivision_labels u j.castSucc k.castSucc) =
      j.succ.insertNth (u j.castSucc) (fun k : Fin n ↦ u k.castSucc) := by
  -- The label tuple behaves the same way: away from the duplicated entry, dropping the last label
  -- commutes with inserting a duplicate into the prefix.
  funext k
  cases k using Fin.succAboveCases j.succ with
  | x =>
      simp [insert_subdivision_labels]
  | p m =>
      rw [← Fin.castSucc_succAbove_castSucc]
      simp [insert_subdivision_labels]

/-- After inserting a breakpoint into a nonterminal interval of the
prefix tuple `fun k ↦ t k.castSucc`, the last prefix point is still the original penultimate
subdivision point. -/
private theorem insert_subdivision_points_castSucc_prefix_last
    {n : ℕ} (t : Fin (n + 2) → I) (j : Fin n) (c : I) :
    (((j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc)) :
        Fin (n + 2) → I) (Fin.last (n + 1))) =
      t (Fin.castSucc (Fin.last n)) := by
  -- Evaluate the inserted prefix tuple at its last point using the generic "above the insertion"
  -- computation rule, then identify the predecessor of the last point.
  have hlt : j.succ.castSucc < Fin.last (n + 1) := by
    simpa using j.succ.castSucc_lt_last
  rw [Fin.insertNth_apply_above hlt]
  have hpred :
      ((Fin.last (n + 1)).pred (by simp )).castSucc =
        Fin.castSucc (Fin.last n) := by
    ext
    simp
  simp [hpred]

/-- The breakpoint-inserted list of subdivision points obtained by
splitting the final interval of `t` at `c`. -/
abbrev split_last_subdivision_points
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) : Fin (n + 3) → I :=
  Fin.snoc (Fin.snoc (Fin.init t) c) (t (Fin.last (n + 1)))

/-- The cover labels for the subdivision obtained by repeating the final
label on the two pieces created by splitting the last interval. -/
abbrev split_last_subdivision_labels
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) :
    Fin (n + 2) → TopologicalSpace.IsOpenCover.Index O :=
  Fin.snoc u (u (Fin.last n))

/-- The refined subdivision keeps the original terminal point as its
new final point. -/
@[simp] theorem split_last_subdivision_points_last
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) :
    split_last_subdivision_points t c (Fin.last (n + 2)) = t (Fin.last (n + 1)) := by
  simp [split_last_subdivision_points]

/-- The refined subdivision keeps the original initial point as its
initial point. -/
@[simp] theorem split_last_subdivision_points_zero
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) :
    split_last_subdivision_points t c 0 = t 0 := by
  simp [split_last_subdivision_points, Fin.init_def]

/-- The inserted breakpoint becomes the penultimate point of the refined
subdivision. -/
@[simp] theorem split_last_subdivision_points_castSucc_last
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) :
    split_last_subdivision_points t c (Fin.castSucc (Fin.last (n + 1))) = c := by
  simp [split_last_subdivision_points]

/-- Away from the final split, cast-successor indices recover the
original subdivision points. -/
@[simp] theorem split_last_subdivision_points_castSucc_castSucc
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) (k : Fin (n + 1)) :
    split_last_subdivision_points t c k.castSucc.castSucc = t k.castSucc := by
  rw [split_last_subdivision_points, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.init_def]

/-- The successor of the original final unchanged prefix point is the
inserted breakpoint. -/
@[simp] theorem split_last_subdivision_points_castSucc_succ_last
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) :
    split_last_subdivision_points t c (Fin.last n).castSucc.succ = c := by
  -- Rewrite the successor of the unchanged final prefix point as a cast-successor so that the
  -- outer `Fin.snoc` exposes the inner breakpoint insertion directly.
  rw [split_last_subdivision_points, ← Fin.castSucc_succ (Fin.last n), Fin.snoc_castSucc]
  simp

/-- The successor of an unchanged refined point is the corresponding
successor in the original subdivision. -/
@[simp] theorem split_last_subdivision_points_castSucc_succ
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) (l : Fin n) :
    split_last_subdivision_points t c l.castSucc.castSucc.succ = t l.castSucc.succ := by
  rw [split_last_subdivision_points, ← Fin.castSucc_succ l.castSucc, Fin.snoc_castSucc,
    ← Fin.castSucc_succ l, Fin.snoc_castSucc, Fin.init_def]

/-- The repeated-label tuple agrees with the original labels on all
cast-successor indices. -/
@[simp] theorem split_last_subdivision_labels_castSucc
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) (k : Fin (n + 1)) :
    split_last_subdivision_labels u k.castSucc = u k := by
  simp [split_last_subdivision_labels]

/-- The new terminal label is the original final label. -/
@[simp] theorem split_last_subdivision_labels_last
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) :
    split_last_subdivision_labels u (Fin.last (n + 1)) = u (Fin.last n) := by
  simp [split_last_subdivision_labels]

/-- Inserting a breakpoint in the terminal interval duplicates the last
label tuple entry, so the arbitrary-insertion label data specializes to the existing split-last
label tuple. -/
@[simp] theorem insert_subdivision_labels_last
    {O : ι → TopologicalSpace.Opens (TopCat.of X)} {n : ℕ}
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) :
    insert_subdivision_labels u (Fin.last n) = split_last_subdivision_labels u := by
  -- At the last interval the arbitrary insertion model and the dedicated split-last model agree
  -- entrywise, so later induction can use the established split-last API as its base case.
  funext k
  cases k using Fin.lastCases with
  | last =>
      simp [insert_subdivision_labels, split_last_subdivision_labels]
  | cast l =>
      simp [insert_subdivision_labels, split_last_subdivision_labels]

/-- Inserting a breakpoint into the terminal interval gives the same
point tuple as the dedicated split-last refinement. -/
@[simp] theorem insert_subdivision_points_last
    {n : ℕ} (t : Fin (n + 2) → I) (c : I) :
    insert_subdivision_points t (Fin.last n) c = split_last_subdivision_points t c := by
  -- Compare the two tuple constructions entrywise on the unchanged prefix, the new breakpoint,
  -- and the final original endpoint.
  funext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simpa [insert_subdivision_points, split_last_subdivision_points, Fin.succ_last] using
      insert_subdivision_points_right_endpoint t (Fin.last n) c
  · refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp [insert_subdivision_points, split_last_subdivision_points]
    · simpa [insert_subdivision_points, split_last_subdivision_points, Fin.init_def] using
        (insert_subdivision_points_unchanged_castSucc t (Fin.last n) c l)

/-- If the last subdivision interval stays inside one chosen open set,
then splitting that interval at an intermediate breakpoint produces a refined subdivision that is
still subordinate to the repeated cover labels. -/
theorem split_last_subdivision_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (c : I)
    (hac : t (Fin.castSucc (Fin.last n)) ≤ c)
    (hcb : c ≤ t (Fin.last (n + 1))) :
    ∀ k : Fin (n + 2),
      Set.range
          (γ.subpath
            ((split_last_subdivision_points t c) k.castSucc)
            ((split_last_subdivision_points t c) k.succ)) ⊆
        O ((split_last_subdivision_labels u) k) := by
  intro k
  -- Split the refined interval index into the unchanged prefix, the new left terminal piece, and
  -- the new right terminal piece created by breaking the original final interval at `c`.
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · -- The final refined interval is the right half of the original last segment.
    have hright :
        Set.range (γ.subpath c (t (Fin.last (n + 1)))) ⊆ O (u (Fin.last n)) :=
      subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu (Fin.last n))
    rw [Fin.succ_last, split_last_subdivision_points_castSucc_last,
      split_last_subdivision_points_last, split_last_subdivision_labels_last]
    exact hright
  · refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · -- The penultimate refined interval is the left half of the original last segment.
      have hleft :
          Set.range (γ.subpath (t (Fin.castSucc (Fin.last n))) c) ⊆ O (u (Fin.last n)) :=
        subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu (Fin.last n))
      rw [split_last_subdivision_points_castSucc_castSucc,
        split_last_subdivision_points_castSucc_succ_last, split_last_subdivision_labels_castSucc]
      exact hleft
    · -- Every earlier refined interval agrees with the corresponding original interval.
      rw [split_last_subdivision_points_castSucc_castSucc,
        split_last_subdivision_points_castSucc_succ, split_last_subdivision_labels_castSucc]
      exact hu l.castSucc

/-- After one recursive unfold of a nonterminal breakpoint insertion,
the remaining prefix composite is exactly the smaller insertion problem on the original prefix
subdivision. -/
private theorem subdivision_morphism_insert_prefix_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin n)
    (c : I)
    (hac : t j.castSucc.castSucc ≤ c)
    (hcb : c ≤ t j.castSucc.succ)
    (hprefix :
      ∀ k : Fin (n + 1),
        Set.range
            (γ.subpath
              ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
                Fin (n + 2) → I) k.castSucc))
              ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
                Fin (n + 2) → I) k.succ))) ⊆
          O ((((j.succ.insertNth (u j.castSucc) (fun l : Fin n ↦ u l.castSucc)) :
            Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) k))) :
    subdivision_morphism O hO hinter S γ
        (t := fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc)
        (u := fun k : Fin (n + 1) ↦ insert_subdivision_labels u j.castSucc k.castSucc)
        (fun k : Fin (n + 1) ↦
          insert_subdivision_subordinate γ t u hu j.castSucc c hac hcb k.castSucc) ≍
      subdivision_morphism O hO hinter S γ
        (t := ((j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc)) :
          Fin (n + 2) → I))
        (u := ((j.succ.insertNth (u j.castSucc) (fun k : Fin n ↦ u k.castSucc)) :
          Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O))
        hprefix := by
  simpa using
    (subdivision_morphism_heq_of_eq
      (hO := hO) (hinter := hinter) (S := S) (γ := γ)
      (t := fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc)
      (u := fun k : Fin (n + 1) ↦ insert_subdivision_labels u j.castSucc k.castSucc)
      (t' := ((j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc)) :
        Fin (n + 2) → I))
      (u' := ((j.succ.insertNth (u j.castSucc) (fun k : Fin n ↦ u k.castSucc)) :
        Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O))
      (ht := insert_subdivision_points_castSucc_prefix t j c)
      (hu := insert_subdivision_labels_castSucc_prefix u j))

/-- Inserting a breakpoint in a nonterminal interval leaves the terminal segment unchanged. -/
private theorem subdivision_morphism_insert_nonterminal_terminal_segment_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin n)
    (c : I)
    (hac : t j.castSucc.castSucc ≤ c)
    (hcb : c ≤ t j.castSucc.succ) :
    local_subpath_morphism O hO hinter S γ
          (insert_subdivision_points t j.castSucc c (Fin.castSucc (Fin.last (n + 1))))
          (insert_subdivision_points t j.castSucc c (Fin.last (n + 2)))
          (insert_subdivision_labels u j.castSucc (Fin.last (n + 1)))
          (insert_subdivision_subordinate γ t u hu j.castSucc c hac hcb (Fin.last (n + 1))) ≍
      local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n)) := by
  have hlast_index :
      j.castSucc.succ.succAbove (Fin.last n) = Fin.last (n + 1) := by
    simp
  have hleft_eq :
      insert_subdivision_points t j.castSucc c (Fin.castSucc (Fin.last (n + 1))) =
        t (Fin.castSucc (Fin.last n)) := by
    simpa [hlast_index] using
      (insert_subdivision_points_unchanged_castSucc t j.castSucc c (Fin.last n))
  have hright_eq :
      insert_subdivision_points t j.castSucc c (Fin.last (n + 2)) =
        t (Fin.last (n + 1)) := by
    have hm : (Fin.last n : Fin (n + 1)) ≠ j.castSucc := by
      exact fun h => j.castSucc_ne_last h.symm
    simp []
  have hlabel_eq :
      insert_subdivision_labels u j.castSucc (Fin.last (n + 1)) =
        u (Fin.last n) := by
    simpa [hlast_index] using
      (insert_subdivision_labels_unchanged u j.castSucc (Fin.last n))
  -- The inserted breakpoint lies strictly before the final interval, so the terminal local
  -- segment of the refined subdivision is literally the original final segment.
  refine local_subpath_morphism_heq_of_eq hO hinter S γ hleft_eq hright_eq hlabel_eq

/-- After unfolding a nonterminal breakpoint insertion once, the
refined subdivision composite is the inserted-prefix composite followed by the unchanged terminal
segment, with the midpoint transport exposed explicitly. -/
private theorem subdivision_morphism_insert_nonterminal_normal_form_with_transport
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin n)
    (c : I)
    (hac : t j.castSucc.castSucc ≤ c)
    (hcb : c ≤ t j.castSucc.succ)
    (hprefix :
      ∀ k : Fin (n + 1),
        Set.range
            (γ.subpath
              ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
                Fin (n + 2) → I) k.castSucc))
              ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
                Fin (n + 2) → I) k.succ))) ⊆
          O ((((j.succ.insertNth (u j.castSucc) (fun l : Fin n ↦ u l.castSucc)) :
            Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) k))) :
    subdivision_morphism O hO hinter S γ
        (t := insert_subdivision_points t j.castSucc c)
        (u := insert_subdivision_labels u j.castSucc)
        (insert_subdivision_subordinate γ t u hu j.castSucc c hac hcb) ≍
      subdivision_morphism O hO hinter S γ
          (t := ((j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc)) :
            Fin (n + 2) → I))
          (u := ((j.succ.insertNth (u j.castSucc) (fun k : Fin n ↦ u k.castSucc)) :
            Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O))
          hprefix ≫
        eqToHom
          (congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z))
            (insert_subdivision_points_castSucc_prefix_last t j c)) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n)) := by
  rw [subdivision_morphism]
  have hprefix_heq :=
    subdivision_morphism_insert_prefix_heq hO hinter S γ t u hu j c hac hcb hprefix
  have htail_heq :=
    subdivision_morphism_insert_nonterminal_terminal_segment_heq hO hinter S γ t u hu j c hac hcb
  set tprefix : Fin (n + 2) → I :=
    ((j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc)) : Fin (n + 2) → I)
  have hsource_point :
      (fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc) 0 =
        tprefix 0 := by
    -- Evaluate the prefix-normalization equality at the initial point.
    simpa only [tprefix] using
      congrArg (fun f : (Fin (n + 2) → I) => f 0)
        (insert_subdivision_points_castSucc_prefix t j c)
  have hsource :
      chosen_cover_object O hO S
          (γ ((fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc) 0)) =
        chosen_cover_object O hO S (γ (tprefix 0)) := by
    -- The refined recursive prefix and the explicit inserted-prefix tuple have the same initial
    -- point because `castSucc` commutes with insertion on the prefix.
    simpa using congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) hsource_point
  have hmid_point :
      (fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc)
          (Fin.last (n + 1)) =
        tprefix (Fin.last (n + 1)) := by
    -- Evaluate the same tuple equality at the recursive breakpoint where the tail begins.
    exact
      congrArg (fun f : (Fin (n + 2) → I) => f (Fin.last (n + 1)))
        (insert_subdivision_points_castSucc_prefix t j c)
  have hmid :
      chosen_cover_object O hO S
          (γ ((fun k : Fin (n + 2) ↦ insert_subdivision_points t j.castSucc c k.castSucc)
            (Fin.last (n + 1)))) =
        chosen_cover_object O hO S (γ (tprefix (Fin.last (n + 1)))) := by
    -- The same prefix-normalization identifies the recursive midpoint where the unchanged tail
    -- starts.
    simpa using congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) hmid_point
  have htarget_point :
      insert_subdivision_points t j.castSucc c (Fin.last (n + 2)) =
        t (Fin.last (n + 1)) := by
    -- Because the split interval is nonterminal, the final subdivision point is untouched.
    have hm : (Fin.last n : Fin (n + 1)) ≠ j.castSucc := by
      exact fun h => j.castSucc_ne_last h.symm
    simp []
  have htarget :
      chosen_cover_object O hO S (γ (insert_subdivision_points t j.castSucc c (Fin.last (n + 2)))) =
        chosen_cover_object O hO S (γ (t (Fin.last (n + 1)))) := by
    -- Apply the unchanged-final-point identity at the chosen endpoint object level.
    exact congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) htarget_point
  have htail_transport :
      local_subpath_morphism O hO hinter S γ
          (insert_subdivision_points t j.castSucc c (Fin.castSucc (Fin.last (n + 1))))
          (insert_subdivision_points t j.castSucc c (Fin.last (n + 2)))
          (insert_subdivision_labels u j.castSucc (Fin.last (n + 1)))
          (insert_subdivision_subordinate γ t u hu j.castSucc c hac hcb (Fin.last (n + 1))) ≍
        eqToHom
          (congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z))
            (insert_subdivision_points_castSucc_prefix_last t j c)) ≫
          local_subpath_morphism O hO hinter S γ
            (t (Fin.castSucc (Fin.last n)))
            (t (Fin.last (n + 1)))
            (u (Fin.last n))
            (hu (Fin.last n)) := by
    -- The tail comparison already proves the refined terminal piece is the original one; add only
    -- the midpoint transport needed to match the codomain of the normalized prefix.
    exact
      (CategoryTheory.heq_eqToHom_comp_iff
        (local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n)))
        (local_subpath_morphism O hO hinter S γ
          (insert_subdivision_points t j.castSucc c (Fin.castSucc (Fin.last (n + 1))))
          (insert_subdivision_points t j.castSucc c (Fin.last (n + 2)))
          (insert_subdivision_labels u j.castSucc (Fin.last (n + 1)))
          (insert_subdivision_subordinate γ t u hu j.castSucc c hac hcb (Fin.last (n + 1))))
        (congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z))
          (insert_subdivision_points_castSucc_prefix_last t j c))).2 htail_heq
  -- Compose the recursive-prefix normalization with the transported tail comparison.
  simpa using
    (CategoryTheory.heq_comp hsource hmid htarget hprefix_heq htail_transport)

/-- Once the explicit inserted-prefix subdivision composite has been
identified with the original recursive prefix composite, the midpoint transport exposed by
`subdivision_morphism_insert_nonterminal_normal_form_with_transport` cancels against the unchanged
terminal local morphism. -/
private theorem subdivision_morphism_insert_nonterminal_transport_cancel
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin n)
    (c : I)
    (hac : t j.castSucc.castSucc ≤ c)
    (hcb : c ≤ t j.castSucc.succ)
    (hprefix :
      ∀ k : Fin (n + 1),
        Set.range
            (γ.subpath
              ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
                Fin (n + 2) → I) k.castSucc))
              ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
                Fin (n + 2) → I) k.succ))) ⊆
          O ((((j.succ.insertNth (u j.castSucc) (fun l : Fin n ↦ u l.castSucc)) :
            Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O) k)))
    (hprefix_eq :
      subdivision_morphism O hO hinter S γ
          (t := ((j.succ.castSucc.insertNth c (fun k : Fin (n + 1) ↦ t k.castSucc)) :
            Fin (n + 2) → I))
          (u := ((j.succ.insertNth (u j.castSucc) (fun k : Fin n ↦ u k.castSucc)) :
            Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O))
          hprefix ≍
        subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc)) :
    subdivision_morphism O hO hinter S γ
        (t := insert_subdivision_points t j.castSucc c)
        (u := insert_subdivision_labels u j.castSucc)
        (insert_subdivision_subordinate γ t u hu j.castSucc c hac hcb) ≍
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n)) := by
  have hnormal :=
    subdivision_morphism_insert_nonterminal_normal_form_with_transport
      hO hinter S γ t u hu j c hac hcb hprefix
  have hmid :
      chosen_cover_object O hO S
          (γ
            ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 1) ↦ t l.castSucc)) :
              Fin (n + 2) → I) (Fin.last (n + 1))))) =
        chosen_cover_object O hO S (γ (t (Fin.castSucc (Fin.last n)))) := by
    -- Evaluate the explicit inserted-prefix tuple at its final breakpoint, then transport that
    -- endpoint object back to the original recursive prefix endpoint.
    simpa using
      congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z))
        (insert_subdivision_points_castSucc_prefix_last t j c)
  have htail_cancel :
      eqToHom hmid ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (hu (Fin.last n)) ≍
      local_subpath_morphism O hO hinter S γ
        (t (Fin.castSucc (Fin.last n)))
        (t (Fin.last (n + 1)))
        (u (Fin.last n))
        (hu (Fin.last n)) := by
    -- The exposed midpoint transport is redundant once the unchanged tail is viewed from the
    -- original recursive breakpoint.
    simp
  -- Replace the explicit inserted-prefix composite by the recursive prefix supplied by the
  -- induction hypothesis, then remove the now-redundant midpoint transport before the unchanged
  -- terminal segment.
  exact hnormal.trans <|
    CategoryTheory.heq_comp rfl
      hmid
      rfl
      hprefix_eq
      htail_cancel

/-- When a breakpoint is inserted before the terminal interval, the
recursively truncated refined subdivision is itself cover-subordinate. This packages the prefix
data in the literal form needed by the nonterminal insertion normal form and by the smaller
induction problem. -/
private theorem inserted_prefix_subdivision_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 3) → I)
    (u : Fin (n + 2) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 2), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin (n + 1))
    (c : I)
    (hac : t j.castSucc.castSucc ≤ c)
    (hcb : c ≤ t j.castSucc.succ) :
    ∀ k : Fin (n + 2),
      Set.range
          (γ.subpath
            ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 2) ↦ t l.castSucc)) :
              Fin (n + 3) → I) k.castSucc))
            ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 2) ↦ t l.castSucc)) :
              Fin (n + 3) → I) k.succ))) ⊆
        O ((((j.succ.insertNth (u j.castSucc) (fun l : Fin (n + 1) ↦ u l.castSucc)) :
          Fin (n + 2) → TopologicalSpace.IsOpenCover.Index O) k)) := by
  intro k
  -- Rewrite the truncated refined tuple back to the ambient inserted subdivision and reuse the
  -- already proved insertion lemma on the original prefix tuple itself.
  simpa [insert_subdivision_points, insert_subdivision_labels] using
    insert_subdivision_subordinate γ
      (fun l : Fin (n + 2) ↦ t l.castSucc)
      (fun l : Fin (n + 1) ↦ u l.castSucc)
      (fun l : Fin (n + 1) ↦ hu l.castSucc)
      j c hac hcb k

/-- After unfolding the split-last refinement once, the remaining
refined prefix composite is the original prefix composite followed by the new left terminal
segment. -/
private theorem subdivision_morphism_split_last_prefix_normal_form
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (c : I)
    (hac : t (Fin.castSucc (Fin.last n)) ≤ c)
    (hcb : c ≤ t (Fin.last (n + 1))) :
    subdivision_morphism O hO hinter S γ
        (t := fun k ↦ split_last_subdivision_points t c k.castSucc)
        (u := fun k ↦ split_last_subdivision_labels u k.castSucc)
        (fun k : Fin (n + 1) ↦ split_last_subdivision_subordinate γ t u hu c hac hcb k.castSucc) ≍
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          c
          (u (Fin.last n))
          (subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu (Fin.last n))) := by
  have hleft :
      Set.range (γ.subpath (t (Fin.castSucc (Fin.last n))) c) ⊆ O (u (Fin.last n)) :=
    subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu (Fin.last n))
  -- Unfold the refined prefix once so that the recursive prefix and the new left terminal piece
  -- can be normalized separately.
  rw [subdivision_morphism]
  have hprefix_rec :
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ (fun j ↦ split_last_subdivision_points t c j.castSucc) k.castSucc)
          (u := fun k ↦ (fun j ↦ split_last_subdivision_labels u j.castSucc) k.castSucc)
          (fun k : Fin n ↦
            (fun j : Fin (n + 1) ↦ split_last_subdivision_subordinate γ t u hu c hac hcb j.castSucc)
              k.castSucc) ≍
        subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) := by
    -- The recursively refined prefix agrees with the original prefix after simplifying the
    -- doubly cast split-last tuples.
    refine subdivision_morphism_heq_of_eq hO hinter S γ ?_ ?_
    · funext k
      simp [Fin.init_def]
    · funext k
      simp
  have hleft_segment :
      local_subpath_morphism O hO hinter S γ
          ((fun j ↦ split_last_subdivision_points t c j.castSucc) (Fin.castSucc (Fin.last n)))
          ((fun j ↦ split_last_subdivision_points t c j.castSucc) (Fin.last (n + 1)))
          ((fun j ↦ split_last_subdivision_labels u j.castSucc) (Fin.last n))
          ((fun j : Fin (n + 1) ↦ split_last_subdivision_subordinate γ t u hu c hac hcb j.castSucc)
            (Fin.last n)) ≍
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          c
          (u (Fin.last n))
          hleft := by
    -- The terminal segment of the refined prefix is exactly the left half of the original last
    -- interval after simplifying the cast-successor indices.
    refine local_subpath_morphism_heq_of_eq hO hinter S γ ?_ ?_ ?_
    · simp [Fin.init_def]
    · simp
    · simp
  have hfull :
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ (fun j ↦ split_last_subdivision_points t c j.castSucc) k.castSucc)
          (u := fun k ↦ (fun j ↦ split_last_subdivision_labels u j.castSucc) k.castSucc)
          (fun k : Fin n ↦
            (fun j : Fin (n + 1) ↦ split_last_subdivision_subordinate γ t u hu c hac hcb j.castSucc)
              k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          ((fun j ↦ split_last_subdivision_points t c j.castSucc) (Fin.castSucc (Fin.last n)))
          ((fun j ↦ split_last_subdivision_points t c j.castSucc) (Fin.last (n + 1)))
          ((fun j ↦ split_last_subdivision_labels u j.castSucc) (Fin.last n))
          ((fun j : Fin (n + 1) ↦ split_last_subdivision_subordinate γ t u hu c hac hcb j.castSucc)
            (Fin.last n)) ≍
        subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          c
          (u (Fin.last n))
          hleft := by
    refine CategoryTheory.heq_comp ?_ ?_ ?_ hprefix_rec hleft_segment
    · simp [Fin.init_def]
    · simp [Fin.init_def]
    · simp
  simpa using hfull

/-- The final segment of the split-last refinement is exactly the right
half of the original terminal interval, viewed as a local cover morphism. -/
private theorem split_last_terminal_local_subpath_morphism
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (c : I)
    (hac : t (Fin.castSucc (Fin.last n)) ≤ c)
    (hcb : c ≤ t (Fin.last (n + 1))) :
    local_subpath_morphism O hO hinter S γ
        (split_last_subdivision_points t c (Fin.last (n + 1)).castSucc)
        (split_last_subdivision_points t c (Fin.last (n + 1 + 1)))
        (split_last_subdivision_labels u (Fin.last (n + 1)))
        (split_last_subdivision_subordinate γ t u hu c hac hcb (Fin.last (n + 1))) ≍
      local_subpath_morphism O hO hinter S γ
        c
        (t (Fin.last (n + 1)))
        (u (Fin.last n))
        (subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu (Fin.last n))) := by
  refine
    local_subpath_morphism_heq_of_eq hO hinter S γ
      (a := split_last_subdivision_points t c (Fin.last (n + 1)).castSucc)
      (a' := c)
      (b := split_last_subdivision_points t c (Fin.last (n + 1 + 1)))
      (b' := t (Fin.last (n + 1)))
      (i := split_last_subdivision_labels u (Fin.last (n + 1)))
      (i' := u (Fin.last n))
      (hsub := split_last_subdivision_subordinate γ t u hu c hac hcb (Fin.last (n + 1)))
      (hsub' := subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu (Fin.last n)))
      ?_ ?_ ?_
  · simp
  · simp
  · simp

/-- After splitting the final interval of a subdivision, the refined
subdivision composite is the unchanged prefix composite followed by the two new terminal local
segment morphisms. -/
private theorem subdivision_morphism_split_last_normal_form
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (c : I)
    (hac : t (Fin.castSucc (Fin.last n)) ≤ c)
    (hcb : c ≤ t (Fin.last (n + 1))) :
    subdivision_morphism O hO hinter S γ
        (t := split_last_subdivision_points t c)
        (u := split_last_subdivision_labels u)
        (split_last_subdivision_subordinate γ t u hu c hac hcb) ≍
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          c
          (u (Fin.last n))
          (subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu (Fin.last n))) ≫
        local_subpath_morphism O hO hinter S γ
          c
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          (subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu (Fin.last n))) := by
  have hleft :
      Set.range (γ.subpath (t (Fin.castSucc (Fin.last n))) c) ⊆ O (u (Fin.last n)) :=
    subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu (Fin.last n))
  have hright :
      Set.range (γ.subpath c (t (Fin.last (n + 1)))) ⊆ O (u (Fin.last n)) :=
    subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu (Fin.last n))
  have hprefix :=
    subdivision_morphism_split_last_prefix_normal_form hO hinter S γ t u hu c hac hcb
  have hright_segment :
      local_subpath_morphism O hO hinter S γ
          (split_last_subdivision_points t c (Fin.last (n + 1)).castSucc)
          (split_last_subdivision_points t c (Fin.last (n + 1 + 1)))
          (split_last_subdivision_labels u (Fin.last (n + 1)))
          (split_last_subdivision_subordinate γ t u hu c hac hcb (Fin.last (n + 1))) ≍
        local_subpath_morphism O hO hinter S γ
          c
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          hright :=
    split_last_terminal_local_subpath_morphism hO hinter S γ t u hu c hac hcb
  -- Unfold the outer recursion once, then replace the refined prefix by the semantic prefix
  -- normal form and identify the terminal right segment by simplification.
  rw [subdivision_morphism]
  have hfull :
      subdivision_morphism O hO hinter S γ
          (t := fun k ↦ split_last_subdivision_points t c k.castSucc)
          (u := fun k ↦ split_last_subdivision_labels u k.castSucc)
          (fun k : Fin (n + 1) ↦ split_last_subdivision_subordinate γ t u hu c hac hcb k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (split_last_subdivision_points t c (Fin.last (n + 1)).castSucc)
          (split_last_subdivision_points t c (Fin.last (n + 1 + 1)))
          (split_last_subdivision_labels u (Fin.last (n + 1)))
          (split_last_subdivision_subordinate γ t u hu c hac hcb (Fin.last (n + 1))) ≍
      (subdivision_morphism O hO hinter S γ
          (t := fun k ↦ t k.castSucc)
          (u := fun k ↦ u k.castSucc)
          (fun k : Fin n ↦ hu k.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          c
          (u (Fin.last n))
          hleft) ≫
        local_subpath_morphism O hO hinter S γ
          c
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          hright := by
    refine CategoryTheory.heq_comp ?_ ?_ ?_ hprefix hright_segment
    · simp [split_last_subdivision_points, Fin.init_def]
    · simp [split_last_subdivision_points, Fin.init_def]
    · simp [split_last_subdivision_points, Fin.init_def]
  exact hfull.trans (heq_of_eq (Category.assoc _ _ _))

/-- Splitting the final subdivision interval at an intermediate
breakpoint does not change the resulting cocone-target subdivision composite. -/
theorem subdivision_morphism_split_last
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (c : I)
    (hac : t (Fin.castSucc (Fin.last n)) ≤ c)
    (hcb : c ≤ t (Fin.last (n + 1))) :
    subdivision_morphism O hO hinter S γ
        (t := split_last_subdivision_points t c)
        (u := split_last_subdivision_labels u)
        (split_last_subdivision_subordinate γ t u hu c hac hcb) ≍
      subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  have hleft :
      Set.range (γ.subpath (t (Fin.castSucc (Fin.last n))) c) ⊆ O (u (Fin.last n)) :=
    subpath_range_subset_of_subpath_range_subset γ le_rfl hac hcb (hu (Fin.last n))
  have hright :
      Set.range (γ.subpath c (t (Fin.last (n + 1)))) ⊆ O (u (Fin.last n)) :=
    subpath_range_subset_of_subpath_range_subset γ hac hcb le_rfl (hu (Fin.last n))
  -- Rewrite the refinement as the unchanged prefix followed by the two split terminal factors.
  have hnormal :=
    subdivision_morphism_split_last_normal_form hO hinter S γ t u hu c hac hcb
  have hcollapse :
      local_subpath_morphism O hO hinter S γ
          (t (Fin.castSucc (Fin.last n)))
          c
          (u (Fin.last n))
          hleft ≫
        local_subpath_morphism O hO hinter S γ
          c
          (t (Fin.last (n + 1)))
          (u (Fin.last n))
          hright =
      local_subpath_morphism O hO hinter S γ
        (t (Fin.castSucc (Fin.last n)))
        (t (Fin.last (n + 1)))
        (u (Fin.last n))
        (hu (Fin.last n)) := by
    -- The last two refined pieces lie in the same open set, so the local van Kampen step merges
    -- them back into the original unsplit terminal piece.
    exact local_subpath_morphism_trans hO hinter S γ _ _ _ hac hcb _ (hu (Fin.last n))
  -- Replace the split terminal factors by the original final segment of the unsplit subdivision.
  simpa [subdivision_morphism, hcollapse] using hnormal

/-- Inserting an intermediate breakpoint into any subordinate
subdivision interval does not change the resulting cocone-target subdivision composite. -/
theorem subdivision_morphism_eq_of_insert_breakpoint
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (j : Fin (n + 1))
    (c : I)
    (hac : t j.castSucc ≤ c)
    (hcb : c ≤ t j.succ) :
    subdivision_morphism O hO hinter S γ
        (t := insert_subdivision_points t j c)
        (u := insert_subdivision_labels u j)
        (insert_subdivision_subordinate γ t u hu j c hac hcb) ≍
      subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  revert t u hu j c hac hcb
  induction n with
  | zero =>
      intro t u hu j c hac hcb
      have hj : j = Fin.last 0 := by
        ext
        simp
      subst hj
      -- The only interval is terminal, so the arbitrary insertion model reduces to split-last.
      have hrewrite :
          subdivision_morphism O hO hinter S γ
              (t := insert_subdivision_points t (Fin.last 0) c)
              (u := insert_subdivision_labels u (Fin.last 0))
              (insert_subdivision_subordinate γ t u hu (Fin.last 0) c hac hcb) ≍
            subdivision_morphism O hO hinter S γ
              (t := split_last_subdivision_points t c)
              (u := split_last_subdivision_labels u)
              (split_last_subdivision_subordinate γ t u hu c hac hcb) := by
        exact
          subdivision_morphism_heq_of_eq hO hinter S γ
            (t := insert_subdivision_points t (Fin.last 0) c)
            (u := insert_subdivision_labels u (Fin.last 0))
            (t' := split_last_subdivision_points t c)
            (u' := split_last_subdivision_labels u)
            (ht := insert_subdivision_points_last t c)
            (hu := insert_subdivision_labels_last u)
      exact hrewrite.trans (subdivision_morphism_split_last hO hinter S γ t u hu c hac hcb)
  | succ n ih =>
      intro t u hu j
      refine Fin.lastCases ?_ ?_ j
      · intro c hac hcb
        -- Terminal insertion is exactly the already proved split-last case.
        have hrewrite :
            subdivision_morphism O hO hinter S γ
                (t := insert_subdivision_points t (Fin.last (n + 1)) c)
                (u := insert_subdivision_labels u (Fin.last (n + 1)))
                (insert_subdivision_subordinate γ t u hu (Fin.last (n + 1)) c hac hcb) ≍
              subdivision_morphism O hO hinter S γ
                (t := split_last_subdivision_points t c)
                (u := split_last_subdivision_labels u)
                (split_last_subdivision_subordinate γ t u hu c hac hcb) := by
          exact
            subdivision_morphism_heq_of_eq hO hinter S γ
              (t := insert_subdivision_points t (Fin.last (n + 1)) c)
              (u := insert_subdivision_labels u (Fin.last (n + 1)))
              (t' := split_last_subdivision_points t c)
              (u' := split_last_subdivision_labels u)
              (ht := insert_subdivision_points_last t c)
              (hu := insert_subdivision_labels_last u)
        exact hrewrite.trans (subdivision_morphism_split_last hO hinter S γ t u hu c hac hcb)
      · intro j c hac hcb
        -- For a nonterminal insertion, compare the recursively truncated refined prefix with the
        -- smaller insertion problem on the original prefix, then cancel the exposed midpoint
        -- transport before the unchanged terminal segment.
        have hprefix :
            ∀ k : Fin (n + 2),
              Set.range
                  (γ.subpath
                    ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 2) ↦ t l.castSucc)) :
                      Fin (n + 3) → I) k.castSucc))
                    ((((j.succ.castSucc.insertNth c (fun l : Fin (n + 2) ↦ t l.castSucc)) :
                      Fin (n + 3) → I) k.succ))) ⊆
                O ((((j.succ.insertNth (u j.castSucc) (fun l : Fin (n + 1) ↦ u l.castSucc)) :
                  Fin (n + 2) → TopologicalSpace.IsOpenCover.Index O) k)) :=
          inserted_prefix_subdivision_subordinate γ t u hu j c hac hcb
        have hprefix_eq :
            subdivision_morphism O hO hinter S γ
                (t := ((j.succ.castSucc.insertNth c (fun k : Fin (n + 2) ↦ t k.castSucc)) :
                  Fin (n + 3) → I))
                (u := ((j.succ.insertNth (u j.castSucc) (fun k : Fin (n + 1) ↦ u k.castSucc)) :
                  Fin (n + 2) → TopologicalSpace.IsOpenCover.Index O))
                hprefix ≍
              subdivision_morphism O hO hinter S γ
                (t := fun k ↦ t k.castSucc)
                (u := fun k ↦ u k.castSucc)
                (fun k : Fin (n + 1) ↦ hu k.castSucc) := by
          simpa [insert_subdivision_points, insert_subdivision_labels] using
            (ih
              (t := fun k : Fin (n + 2) ↦ t k.castSucc)
              (u := fun k : Fin (n + 1) ↦ u k.castSucc)
              (hu := fun k : Fin (n + 1) ↦ hu k.castSucc)
              (j := j)
              (c := c)
              (hac := hac)
              (hcb := hcb))
        simpa [subdivision_morphism] using
          (subdivision_morphism_insert_nonterminal_transport_cancel
            hO hinter S γ t u hu j c hac hcb hprefix hprefix_eq)

/-- A finite refinement schedule between two subdivisions of the same
path, generated by repeatedly inserting a breakpoint inside an existing subdivision interval and
duplicating that interval's cover label on the two resulting pieces. -/
inductive subdivision_refinement
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y) :
    {n m : ℕ} →
      (t : Fin (n + 1) → I) →
      (u : Fin n → TopologicalSpace.IsOpenCover.Index O) →
      (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) →
      (t' : Fin (m + 1) → I) →
      (u' : Fin m → TopologicalSpace.IsOpenCover.Index O) →
      (hu' : ∀ k : Fin m, Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)) →
      Prop
  | refl {n : ℕ}
      (t : Fin (n + 1) → I)
      (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
      (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
      subdivision_refinement γ t u hu t u hu
  | insert {n m : ℕ}
      {t : Fin (n + 1) → I}
      {u : Fin n → TopologicalSpace.IsOpenCover.Index O}
      {hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)}
      {t' : Fin (m + 2) → I}
      {u' : Fin (m + 1) → TopologicalSpace.IsOpenCover.Index O}
      {hu' : ∀ k : Fin (m + 1), Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)}
      (h : subdivision_refinement γ t u hu t' u' hu')
      (j : Fin (m + 1))
      (c : I)
      (hac : t' j.castSucc ≤ c)
      (hcb : c ≤ t' j.succ) :
      subdivision_refinement γ t u hu
        (insert_subdivision_points t' j c)
        (insert_subdivision_labels u' j)
        (insert_subdivision_subordinate γ t' u' hu' j c hac hcb)

/-- Any finite refinement schedule built from repeated breakpoint
insertions leaves the resulting subdivision composite unchanged up to the endpoint transports
already isolated in the one-step insertion theorem. -/
theorem subdivision_morphism_heq_of_refinement
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n m : ℕ}
    {t : Fin (n + 1) → I}
    {u : Fin n → TopologicalSpace.IsOpenCover.Index O}
    {hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)}
    {t' : Fin (m + 1) → I}
    {u' : Fin m → TopologicalSpace.IsOpenCover.Index O}
    {hu' : ∀ k : Fin m, Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)}
    (href : subdivision_refinement (O := O) γ t u hu t' u' hu') :
    subdivision_morphism O hO hinter S γ
        (t := t')
        (u := u')
        hu' ≍
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  induction href with
  | refl t u hu =>
      -- The trivial refinement compares a subdivision with itself.
      rfl
  | @insert m t u hu t' u' hu' href j c hac hcb ih =>
      -- First remove the final insertion step by the one-step insertion theorem, then continue
      -- along the shorter refinement schedule.
      exact
        (subdivision_morphism_eq_of_insert_breakpoint
          (hO := hO) (hinter := hinter) (S := S) (γ := γ)
          (t := t') (u := u') (hu := hu') (j := j) (c := c) (hac := hac) (hcb := hcb)).trans ih

/-- Every subdivision obtained from a monotone one by a finite
refinement schedule is still monotone. -/
theorem subdivision_refinement_monotone
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n m : ℕ}
    {t : Fin (n + 1) → I}
    {u : Fin n → TopologicalSpace.IsOpenCover.Index O}
    {hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)}
    {t' : Fin (m + 1) → I}
    {u' : Fin m → TopologicalSpace.IsOpenCover.Index O}
    {hu' : ∀ k : Fin m, Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)}
    (ht : Monotone t)
    (href : subdivision_refinement (O := O) γ t u hu t' u' hu') :
    Monotone t' := by
  -- Follow the refinement witness itself: every insertion step preserves monotonicity by the
  -- previous lemma.
  induction href with
  | refl t u hu =>
      exact ht
  | @insert m t u hu t' u' hu' href j c hac hcb ih =>
      exact insert_subdivision_points_monotone (ih ht) j c hac hcb

/-- Every finite refinement schedule preserves the initial and terminal
breakpoints of an endpoint-normalized subdivision. -/
theorem subdivision_refinement_endpoints
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n m : ℕ}
    {t : Fin (n + 1) → I}
    {u : Fin n → TopologicalSpace.IsOpenCover.Index O}
    {hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)}
    {t' : Fin (m + 1) → I}
    {u' : Fin m → TopologicalSpace.IsOpenCover.Index O}
    {hu' : ∀ k : Fin m, Set.range (γ.subpath (t' k.castSucc) (t' k.succ)) ⊆ O (u' k)}
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (href : subdivision_refinement (O := O) γ t u hu t' u' hu') :
    t' 0 = 0 ∧ t' (Fin.last m) = 1 := by
  -- Refinement inserts points only in the interior of existing intervals, so the two endpoints
  -- remain fixed throughout the schedule.
  induction href with
  | refl t u hu =>
      exact ⟨ht0, ht1⟩
  | @insert m t u hu t' u' hu' href j c hac hcb ih =>
      rcases ih ht0 ht1 with ⟨h0, h1⟩
      exact ⟨by simp [h0] ,
        by simp [h1] ⟩

/-- Any point lying between the first and last points of a monotone
breakpoint tuple lies in one of its subdivision intervals. -/
theorem exists_subdivision_interval_of_monotone
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (hmono : Monotone t)
    (c : I)
    (hc0 : t 0 ≤ c)
    (hc1 : c ≤ t (Fin.last (n + 1)))
    :
    ∃ j : Fin (n + 1), t j.castSucc ≤ c ∧ c ≤ t j.succ := by
  -- Peel intervals from the right. Either `c` already lies in the unchanged prefix, or it lies in
  -- the last interval.
  induction n with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · exact hc0
      · exact hc1
  | succ n ih =>
      by_cases hc : c ≤ t (Fin.castSucc (Fin.last (n + 1)))
      · obtain ⟨j, hj_left, hj_right⟩ :=
          ih
            (fun k : Fin (n + 2) ↦ t k.castSucc)
            (fun a b hab ↦ hmono hab)
            (by simpa using hc0)
            (by simpa using hc)
        exact ⟨j.castSucc, hj_left, hj_right⟩
      · refine ⟨Fin.last (n + 1), ?_, ?_⟩
        · exact le_of_not_ge hc
        · exact hc1

/-- Repeatedly inserting a finite family of points into an
endpoint-normalized monotone subdivision produces a refinement whose breakpoint tuple contains all
of those points. -/
theorem subdivision_refinement_insert_finite_points
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (htmono : Monotone t)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (n + 1)) = 1) :
    ∀ {m : ℕ} (s : Fin m → I),
      ∃ N : ℕ,
        ∃ w : Fin (N + 2) → I,
          ∃ v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O,
            ∃ hv :
              ∀ k : Fin (N + 1),
                Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k),
              subdivision_refinement γ t u hu w v hv ∧
                ∀ j : Fin m, ∃ k : Fin (N + 2), w k = s j := by
  intro m
  induction m with
  | zero =>
      intro s
      -- With no extra points to insert, the original subdivision already does the job.
      refine ⟨n, t, u, hu, subdivision_refinement.refl t u hu, ?_⟩
      intro j
      exact Fin.elim0 j
  | succ m ih =>
      intro s
      -- First refine so that all tail points `s 1, ..., s m` already occur in the breakpoint
      -- tuple; the leading point `s 0` will then be inserted into the resulting monotone tuple.
      obtain ⟨N, w, v, hv, href, htail⟩ := ih (fun j : Fin m ↦ s j.succ)
      have hwmono : Monotone w := subdivision_refinement_monotone γ htmono href
      have hwend : w 0 = 0 ∧ w (Fin.last (N + 1)) = 1 :=
        subdivision_refinement_endpoints γ ht0 ht1 href
      rcases hwend with ⟨hw0, hw1⟩
      obtain ⟨j, hj_left, hj_right⟩ :=
        exists_subdivision_interval_of_monotone
          w
          hwmono
          (s 0)
          (by simp [hw0] )
          (by rw [hw1]; exact (s 0).2.2)
      let w' : Fin (N + 3) → I := insert_subdivision_points w j (s 0)
      let v' : Fin (N + 2) → TopologicalSpace.IsOpenCover.Index O := insert_subdivision_labels v j
      let hv' :
          ∀ k : Fin (N + 2),
            Set.range (γ.subpath (w' k.castSucc) (w' k.succ)) ⊆ O (v' k) :=
        insert_subdivision_subordinate γ w v hv j (s 0) hj_left hj_right
      refine ⟨N + 1, w', v', hv', subdivision_refinement.insert href j (s 0) hj_left hj_right, ?_⟩
      intro l
      refine Fin.cases ?_ ?_ l
      · -- The freshly inserted breakpoint occupies the new inserted coordinate.
        refine ⟨j.succ.castSucc, ?_⟩
        simpa [w'] using insert_subdivision_points_inserted w j (s 0)
      · intro l
        -- Every previously recorded tail point survives at the corresponding `succAbove` index.
        obtain ⟨k, hk⟩ := htail l
        refine ⟨j.succ.castSucc.succAbove k, ?_⟩
        calc
          w' (j.succ.castSucc.succAbove k) = w k := by
            simpa [w'] using insert_subdivision_points_succAbove w j (s 0) k
          _ = s l.succ := hk

/-- The finite breakpoint-insertion engine can be packaged together with
the monotonicity, endpoint-normalization, and breakpoint-containment data of the resulting refined
tuple. -/
theorem subdivision_refinement_insert_finite_points_endpoint_data
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 2) → I)
    (u : Fin (n + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (n + 1), Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (htmono : Monotone t)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last (n + 1)) = 1)
    {m : ℕ}
    (s : Fin m → I) :
    ∃ N : ℕ,
      ∃ w : Fin (N + 2) → I,
        ∃ v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O,
          ∃ hv :
            ∀ k : Fin (N + 1),
              Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k),
            subdivision_refinement γ t u hu w v hv ∧
              Monotone w ∧
              w 0 = 0 ∧
              w (Fin.last (N + 1)) = 1 ∧
              ∀ j : Fin m, ∃ k : Fin (N + 2), w k = s j := by
  obtain ⟨N, w, v, hv, href, hcontains⟩ :=
    subdivision_refinement_insert_finite_points γ t u hu htmono ht0 ht1 s
  have hwmono : Monotone w := by
    -- Any tuple built by a finite refinement schedule from a monotone tuple is still monotone.
    exact subdivision_refinement_monotone γ htmono href
  have hwend : w 0 = 0 ∧ w (Fin.last (N + 1)) = 1 := by
    -- The insertion schedule never changes the two endpoints of the tuple.
    exact subdivision_refinement_endpoints γ ht0 ht1 href
  rcases hwend with ⟨hw0, hw1⟩
  refine ⟨N, w, v, hv, href, hwmono, hw0, hw1, hcontains⟩

/-- The finite insertion engine also applies to any endpoint-normalized
nontrivial subdivision indexed by `Fin (n + 1)` by first viewing `n` as a successor. -/
theorem subdivision_refinement_insert_finite_points_of_nontrivial
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (hn : n ≠ 0)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (htmono : Monotone t)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    {m : ℕ}
    (s : Fin m → I) :
    ∃ N : ℕ,
      ∃ w : Fin (N + 1) → I,
        ∃ v : Fin N → TopologicalSpace.IsOpenCover.Index O,
          ∃ hv :
            ∀ k : Fin N,
              Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k),
            subdivision_refinement γ t u hu w v hv ∧
              Monotone w ∧
              w 0 = 0 ∧
              w (Fin.last N) = 1 ∧
              ∀ j : Fin m, ∃ k : Fin (N + 1), w k = s j := by
  -- Rewrite the nontrivial subdivision length as a successor, then apply the existing insertion
  -- engine without any further index transport in the main argument.
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨n', rfl⟩
  obtain ⟨N, w, v, hv, href, hwmono, hw0, hw1, hcontains⟩ :=
    subdivision_refinement_insert_finite_points_endpoint_data
      (γ := γ)
      (t := t)
      (u := u)
      (hu := hu)
      (htmono := htmono)
      (ht0 := ht0)
      (ht1 := ht1)
      (s := s)
  exact ⟨N + 1, w, v, hv, href, hwmono, hw0, hw1, hcontains⟩

/-- The chosen subdivision of a path has a refinement whose monotone, endpoint-normalized
breakpoint tuple contains every breakpoint of any specified nontrivial subordinate subdivision. -/
theorem chosen_explicit_subdivision_common_refinement
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (hmono : Monotone t)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    ∃ N : ℕ,
      ∃ w : Fin (N + 1) → I,
        ∃ vChosen : Fin N → TopologicalSpace.IsOpenCover.Index O,
          ∃ hvChosen :
            ∀ k : Fin N,
              Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (vChosen k),
            subdivision_refinement γ
                (chosen_subdivision_points O hO γ)
                (chosen_subdivision_labels O hO γ)
                (chosen_subdivision_subordinate O hO γ)
                w
                vChosen
                hvChosen ∧
              Monotone w ∧
              w 0 = 0 ∧
              w (Fin.last N) = 1 ∧
              ∀ j : Fin (n + 1), ∃ k : Fin (N + 1), w k = t j := by
  let _ := hn
  let _ := ht0
  let _ := ht1
  let _ := hmono
  let _ := u
  let _ := hu
  obtain ⟨N, w, vChosen, hvChosen, hrefChosen, hwmono, hw0, hw1, hcontains⟩ :=
    subdivision_refinement_insert_finite_points_of_nontrivial
      (γ := γ)
      (t := chosen_subdivision_points O hO γ)
      (hn := chosen_subdivision_length_ne_zero O hO γ)
      (u := chosen_subdivision_labels O hO γ)
      (hu := chosen_subdivision_subordinate O hO γ)
      (htmono := chosen_subdivision_points_monotone O hO γ)
      (ht0 := chosen_subdivision_points_zero O hO γ)
      (ht1 := chosen_subdivision_points_last O hO γ)
      (s := t)
  -- The shared tuple is exactly the chosen-side refinement containing all explicit breakpoints.
  exact ⟨N, w, vChosen, hvChosen, hrefChosen, hwmono, hw0, hw1, hcontains⟩

/-- Once every explicit breakpoint occurs among the shared tuple points,
no explicit breakpoint can lie strictly between two consecutive shared breakpoints. -/
private theorem shared_tuple_breakpoint_not_strictly_between_consecutive
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (hcontains : ∀ j : Fin (n + 1), ∃ k : Fin (N + 1), w k = t j) :
    ∀ (k : Fin N) (j : Fin (n + 1)), ¬ (w k.castSucc < t j ∧ t j < w k.succ) := by
  intro k j hbetween
  obtain ⟨l, hl⟩ := hcontains j
  have hkltl : k.castSucc < l := by
    -- A breakpoint strictly above `w k.castSucc` cannot occur at or before `k.castSucc`.
    by_contra hnot
    have hle : l ≤ k.castSucc := le_of_not_gt hnot
    have hwle : w l ≤ w k.castSucc := hwmono hle
    exact not_lt_of_ge (by simpa [hl] using hwle) hbetween.1
  have hltk : l < k.succ := by
    -- The same breakpoint also lies strictly below `w k.succ`, so it cannot occur at or after
    -- `k.succ`.
    by_contra hnot
    have hle : k.succ ≤ l := le_of_not_gt hnot
    have hwle : w k.succ ≤ w l := hwmono hle
    exact not_lt_of_ge (by simpa [hl] using hwle) hbetween.2
  have hkltl' : k.1 < l.1 := hkltl
  have hltk' : l.1 ≤ k.1 := by
    have h' : l.1 < k.succ.1 := hltk
    simpa [Fin.succ] using h'
  omega

/-- If every explicit breakpoint occurs in a shared monotone tuple, then
each consecutive shared interval lies in one explicit interval. -/
private theorem shared_tuple_interval_owner_of_breakpoint_containment
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (htmono : Monotone t)
    (hwmono : Monotone w)
    (hcontains : ∀ j : Fin (n + 1), ∃ k : Fin (N + 1), w k = t j) :
    ∃ owner : Fin N → Fin n,
      ∀ k : Fin N, t (owner k).castSucc ≤ w k.castSucc ∧ w k.succ ≤ t (owner k).succ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
  classical
  have howner_exists :
      ∀ k : Fin N, ∃ j : Fin (m + 1), t j.castSucc ≤ w k.castSucc ∧ w k.succ ≤ t j.succ := by
    intro k
    by_cases hdeg : w k.castSucc = w k.succ
    · -- If the shared interval is degenerate, any explicit interval containing that point works.
      obtain ⟨j, hj_left, hj_right⟩ :=
        exists_subdivision_interval_of_monotone t htmono (w k.castSucc)
          (by simp [ht0] )
          (by rw [ht1]; exact (w k.castSucc).2.2)
      exact ⟨j, hj_left, by simpa [hdeg] using hj_right⟩
    · have hstep : w k.castSucc ≤ w k.succ := by
        exact hwmono (le_of_lt (by simp ))
      have hab : w k.castSucc < w k.succ := lt_of_le_of_ne hstep hdeg
      let half : I := ⟨(1 : ℝ) / 2, by norm_num⟩
      let c : I := Set.Icc.convexComb (w k.castSucc) (w k.succ) half
      have hleft_mid : w k.castSucc < c := by
        -- The midpoint of a nondegenerate shared interval is strictly above its left endpoint.
        change ((w k.castSucc : ℝ) < (c : ℝ))
        rw [show (c : ℝ) = (Set.Icc.convexComb (w k.castSucc) (w k.succ) half : I) by rfl]
        rw [Set.Icc.coe_convexComb]
        simp [half]
        nlinarith [show ((w k.castSucc : I) : ℝ) < w k.succ by exact hab]
      have hright_mid : c < w k.succ := by
        -- The same midpoint is strictly below the right endpoint.
        change ((c : ℝ) < (w k.succ : ℝ))
        rw [show (c : ℝ) = (Set.Icc.convexComb (w k.castSucc) (w k.succ) half : I) by rfl]
        rw [Set.Icc.coe_convexComb]
        simp [half]
        nlinarith [show ((w k.castSucc : I) : ℝ) < w k.succ by exact hab]
      obtain ⟨j, hj_left, hj_right⟩ :=
        exists_subdivision_interval_of_monotone t htmono c
          (by simp [c, ht0] )
          (by rw [ht1]; exact c.2.2)
      have hleft : t j.castSucc ≤ w k.castSucc := by
        -- If the left explicit endpoint were still above `w k.castSucc`, it would give a forbidden
        -- explicit breakpoint strictly inside the shared interval.
        by_contra hnot
        have hstrict : w k.castSucc < t j.castSucc := lt_of_not_ge hnot
        exact
          (shared_tuple_breakpoint_not_strictly_between_consecutive t w hwmono hcontains
            k j.castSucc) ⟨hstrict, lt_of_le_of_lt hj_left hright_mid⟩
      have hright : w k.succ ≤ t j.succ := by
        -- The same argument rules out the right explicit endpoint lying strictly before
        -- `w k.succ`.
        by_contra hnot
        have hstrict : t j.succ < w k.succ := lt_of_not_ge hnot
        exact
          (shared_tuple_breakpoint_not_strictly_between_consecutive t w hwmono hcontains
            k j.succ) ⟨lt_of_lt_of_le hleft_mid hj_right, hstrict⟩
      exact ⟨j, hleft, hright⟩
  refine ⟨fun k ↦ Classical.choose (howner_exists k), ?_⟩
  intro k
  -- Unpack the explicit interval chosen for this shared segment.
  exact Classical.choose_spec (howner_exists k)

/-- If every explicit breakpoint occurs in a shared endpoint-normalized
monotone tuple, then the shared tuple admits a coherent monotone list of breakpoint cutpoints. -/
theorem shared_tuple_breakpoint_cutpoints
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (hw0 : w 0 = 0)
    (hw1 : w (Fin.last N) = 1)
    (htmono : Monotone t)
    (hwmono : Monotone w)
    (hcontains : ∀ j : Fin (n + 1), ∃ k : Fin (N + 1), w k = t j) :
    ∃ sigma : Fin (n + 1) → Fin (N + 1),
      sigma 0 = 0 ∧
      sigma (Fin.last n) = Fin.last N ∧
      Monotone sigma ∧
      ∀ j : Fin (n + 1), w (sigma j) = t j := by
  classical
  have hcontains_nat :
      ∀ j : Fin (n + 1), ∃ m : ℕ, ∃ k : Fin (N + 1), k.1 = m ∧ w k = t j := by
    intro j
    obtain ⟨k, hk⟩ := hcontains j
    exact ⟨k.1, k, rfl, hk⟩
  let leastOccurrence : Fin (n + 1) → Fin (N + 1) := fun j ↦
    Classical.choose (Nat.find_spec (hcontains_nat j))
  have hleast_eq : ∀ j : Fin (n + 1), w (leastOccurrence j) = t j := by
    intro j
    exact (Classical.choose_spec (Nat.find_spec (hcontains_nat j))).2
  have hleast_min :
      ∀ (j : Fin (n + 1)) (k : Fin (N + 1)),
        w k = t j → leastOccurrence j ≤ k := by
    intro j k hk
    have hfind_val : (leastOccurrence j).1 = Nat.find (hcontains_nat j) := by
      exact (Classical.choose_spec (Nat.find_spec (hcontains_nat j))).1
    by_contra hnot
    have hklt : k.1 < Nat.find (hcontains_nat j) := by
      have hklt' : k.1 < (leastOccurrence j).1 := lt_of_not_ge hnot
      simpa [hfind_val] using hklt'
    exact (Nat.find_min (hcontains_nat j) hklt) ⟨k, rfl, hk⟩
  let sigma : Fin (n + 1) → Fin (N + 1) := fun j ↦
    if hj : j = Fin.last n then Fin.last N else leastOccurrence j
  have hsigma_zero : sigma 0 = 0 := by
    have hzero_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have hval : 0 = n := by
        simpa using congrArg Fin.val h
      exact hn hval.symm
    have hleast_zero :
        leastOccurrence 0 = 0 := by
      apply le_antisymm
      · exact hleast_min 0 0 (by simpa [ht0] using hw0)
      · exact Fin.zero_le _
    simp [sigma, hzero_ne_last, hleast_zero]
  have hsigma_last : sigma (Fin.last n) = Fin.last N := by
    simp [sigma]
  have hsigma_mono : Monotone sigma := by
    refine Fin.monotone_iff_le_succ.2 ?_
    intro k
    have hleft :
        sigma k.castSucc = leastOccurrence k.castSucc := by
      simp [sigma, Fin.castSucc_ne_last]
    by_cases hk : k.succ = Fin.last n
    · -- The terminal breakpoint is sent to the terminal point of the shared tuple.
      simpa [sigma, hk, hleft] using (Fin.le_last (leastOccurrence k.castSucc))
    · have hstep :
          leastOccurrence k.castSucc ≤ leastOccurrence k.succ := by
        by_contra hnot
        have hlt : leastOccurrence k.succ < leastOccurrence k.castSucc := lt_of_not_ge hnot
        have hback : t k.succ ≤ t k.castSucc := by
          -- A smaller occurrence of the later breakpoint would force the later value to be no
          -- larger than the earlier one.
          simpa [hleast_eq] using hwmono (le_of_lt hlt)
        have hforward : t k.castSucc ≤ t k.succ := htmono (Fin.castSucc_le_succ k)
        have hvalue_eq : t k.succ = t k.castSucc := le_antisymm hback hforward
        have hsame_value :
            w (leastOccurrence k.succ) = t k.castSucc := by
          simpa [hvalue_eq] using hleast_eq k.succ
        exact hnot (hleast_min k.castSucc (leastOccurrence k.succ) hsame_value)
      have hright :
          sigma k.succ = leastOccurrence k.succ := by
        simp [sigma, hk]
      simpa [hleft, hright] using hstep
  have hsigma_eq : ∀ j : Fin (n + 1), w (sigma j) = t j := by
    intro j
    by_cases hj : j = Fin.last n
    · subst hj
      simpa [hsigma_last, ht1] using hw1
    · simp [sigma, hj, hleast_eq]
  refine ⟨sigma, hsigma_zero, hsigma_last, hsigma_mono, hsigma_eq⟩

/-- A monotone sequence of cutpoints from `0` to the final shared
breakpoint partitions the shared intervals into unique consecutive blocks. -/
theorem shared_tuple_cutpoint_block_existsUnique
    {n N : ℕ}
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma) :
    ∀ k : Fin N, ∃! j : Fin n, sigma j.castSucc ≤ k.castSucc ∧ k.succ ≤ sigma j.succ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
  intro k
  classical
  let admissible : ℕ → Prop := fun j =>
    ∃ hj : j < m + 1, k.castSucc < sigma ((⟨j, hj⟩ : Fin (m + 1)).succ)
  have hadmissible : ∃ j, admissible j := by
    refine ⟨m, ?_⟩
    refine ⟨Nat.lt_succ_self m, ?_⟩
    have hlast :
        ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ : Fin (m + 2)) = Fin.last (m + 1) := by
      ext
      simp
    rw [hlast]
    rw [hsigma1]
    exact Fin.castSucc_lt_last k
  let jNat := Nat.find hadmissible
  have hjNat_spec : admissible jNat := Nat.find_spec hadmissible
  obtain ⟨hjNat_lt, hjNat_right⟩ := hjNat_spec
  let j : Fin (m + 1) := ⟨jNat, hjNat_lt⟩
  have hj_right : k.succ ≤ sigma j.succ := by
    change k.1 + 1 ≤ (sigma j.succ).1
    exact Nat.succ_le_of_lt (show k.1 < (sigma j.succ).1 from hjNat_right)
  have hj_left : sigma j.castSucc ≤ k.castSucc := by
    by_contra hleft
    have hklt_left : k.castSucc < sigma j.castSucc := lt_of_not_ge hleft
    by_cases hjzero : jNat = 0
    · have hzero_left : sigma j.castSucc ≤ k.castSucc := by
        simp [j, hjzero, hsigma0]
      exact hleft hzero_left
    · have hjpos : 0 < jNat := Nat.pos_of_ne_zero hjzero
      have hjPred_lt : jNat - 1 < m + 1 := by
        omega
      have hpred_admissible : admissible (jNat - 1) := by
        refine ⟨hjPred_lt, ?_⟩
        have hpred_index :
            ((⟨jNat - 1, hjPred_lt⟩ : Fin (m + 1)).succ : Fin (m + 2)) = j.castSucc := by
          ext
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)
        rw [hpred_index]
        exact hklt_left
      have hmin := Nat.find_min' hadmissible hpred_admissible
      omega
  refine ⟨j, ⟨hj_left, hj_right⟩, ?_⟩
  intro j' hj'
  have hj'_right : k.castSucc < sigma j'.succ := by
    change k.1 < (sigma j'.succ).1
    exact lt_of_lt_of_le (Nat.lt_succ_self k.1) (show k.1 + 1 ≤ (sigma j'.succ).1 from hj'.2)
  have hj'_admissible : admissible j'.1 := by
    refine ⟨j'.is_lt, ?_⟩
    simpa using hj'_right
  have hj_le : jNat ≤ j'.1 := Nat.find_min' hadmissible hj'_admissible
  have hj_fin_le : j ≤ j' := hj_le
  by_contra hne
  have hj_lt : j < j' := lt_of_le_of_ne hj_fin_le (by
    intro h
    exact hne h.symm)
  have hj_right' : k.castSucc < sigma j.succ := by
    change k.1 < (sigma j.succ).1
    exact lt_of_lt_of_le (Nat.lt_succ_self k.1) (show k.1 + 1 ≤ (sigma j.succ).1 from hj_right)
  have hsucc_le : j.succ ≤ j'.castSucc := by
    change j.1 + 1 ≤ j'.1
    exact Nat.succ_le_of_lt hj_lt
  have hsigma_le : sigma j.succ ≤ sigma j'.castSucc := hsigmamono hsucc_le
  exact not_lt_of_ge (le_trans hsigma_le hj'.1) hj_right'

/-- The canonical explicit interval associated to a shared interval is the
unique cutpoint block determined by the monotone cutpoint sequence `sigma`. -/
noncomputable def shared_tuple_cutpoint_block
    {n N : ℕ}
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma) :
    Fin N → Fin n :=
  fun k ↦
    Classical.choose <|
      ExistsUnique.exists <|
        shared_tuple_cutpoint_block_existsUnique hn sigma hsigma0 hsigma1 hsigmamono k

/-- The canonical cutpoint block of a shared interval is bounded by the
two consecutive cutpoints that define that block. -/
theorem shared_tuple_cutpoint_block_spec
    {n N : ℕ}
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (k : Fin N) :
    sigma (shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k).castSucc ≤
        k.castSucc ∧
      k.succ ≤ sigma (shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k).succ := by
  exact
    Classical.choose_spec <|
      ExistsUnique.exists <|
        shared_tuple_cutpoint_block_existsUnique hn sigma hsigma0 hsigma1 hsigmamono k

/-- If the endpoints of a shared interval lie between two consecutive
cutpoints of `sigma`, then the canonical cutpoint block attached to that shared interval is exactly
that explicit block. -/
theorem shared_tuple_cutpoint_block_eq_of_between
    {n N : ℕ}
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (j : Fin n)
    (k : Fin N)
    (hj_left : sigma j.castSucc ≤ k.castSucc)
    (hj_right : k.succ ≤ sigma j.succ) :
    shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k = j := by
  obtain ⟨j₀, hj₀, hjunique⟩ :=
    shared_tuple_cutpoint_block_existsUnique hn sigma hsigma0 hsigma1 hsigmamono k
  -- Compare the canonical chosen block and the proposed block `j` against the same uniqueness
  -- witness for the cutpoint partition.
  have hchosen :
      shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k = j₀ :=
    hjunique _ (shared_tuple_cutpoint_block_spec hn sigma hsigma0 hsigma1 hsigmamono k)
  have hj :
      j = j₀ :=
    hjunique _ ⟨hj_left, hj_right⟩
  exact hchosen.trans hj.symm

/-- Relabelling each shared interval by its canonical cutpoint block
produces the explicit-side labels on the shared tuple. -/
noncomputable abbrev shared_tuple_cutpoint_labels
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {n N : ℕ}
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma) :
    Fin N → TopologicalSpace.IsOpenCover.Index O :=
  fun k ↦ u (shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k)

/-- On a fixed sigma-block, the canonical shared-tuple label is the
explicit label of that block. -/
theorem shared_tuple_cutpoint_labels_eq_of_between
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {n N : ℕ}
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (j : Fin n)
    (k : Fin N)
    (hj_left : sigma j.castSucc ≤ k.castSucc)
    (hj_right : k.succ ≤ sigma j.succ) :
    shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono k = u j := by
  -- The canonical shared label is defined by applying `u` to the canonical cutpoint block.
  simp [shared_tuple_cutpoint_labels,
    shared_tuple_cutpoint_block_eq_of_between hn sigma hsigma0 hsigma1 hsigmamono j k hj_left
      hj_right]

/-- Each shared interval stays inside the explicit cover member indexed
by its canonical cutpoint block. -/
theorem shared_tuple_cutpoint_block_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (hn : n ≠ 0)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin (n + 1), w (sigma j) = t j)
    (hwmono : Monotone w)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k)) :
    ∀ k : Fin N,
      Set.range
          (γ.subpath (w k.castSucc) (w k.succ)) ⊆
        O (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono k) := by
  intro k
  let j := shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k
  have hj :=
    shared_tuple_cutpoint_block_spec hn sigma hsigma0 hsigma1 hsigmamono k
  have hj_left :
      t j.castSucc ≤ w k.castSucc := by
    calc
      t j.castSucc = w (sigma j.castSucc) := by
        symm
        exact hsigmaeq j.castSucc
      _ ≤ w k.castSucc := hwmono hj.1
  have hj_right :
      w k.succ ≤ t j.succ := by
    calc
      w k.succ ≤ w (sigma j.succ) := hwmono hj.2
      _ = t j.succ := hsigmaeq j.succ
  -- The shared interval is a smaller subpath of the explicit interval indexed by its cutpoint
  -- block, so it inherits that explicit interval's cover label.
  exact
    subpath_range_subset_of_subpath_range_subset γ
      hj_left
      (hwmono (le_of_lt (by simp )))
      hj_right
      (hu j)

/-- If two consecutive explicit cutpoints are sent to the same shared
breakpoint, then the corresponding explicit interval is degenerate. -/
theorem explicit_interval_eq_of_sigma_eq
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigmaeq : ∀ j : Fin (n + 1), w (sigma j) = t j)
    (j : Fin n)
    (hdeg : sigma j.castSucc = sigma j.succ) :
    t j.castSucc = t j.succ := by
  -- Compare both explicit endpoints through the coincident shared breakpoint.
  calc
    t j.castSucc = w (sigma j.castSucc) := by
      symm
      exact hsigmaeq j.castSucc
    _ = w (sigma j.succ) := by rw [hdeg]
    _ = t j.succ := hsigmaeq j.succ
