/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.VanKampen.Refinement
public import ReasLib.AlgebraicTopology.VanKampen.CutpointDecomposition

/-!
# Independence of the subdivision

On a common refinement, each block of intervals labelled by a single cover
member contributes the morphism of the corresponding original interval.
Collapsing the blocks shows that any monotone subordinate subdivision with
endpoints `0` and `1` gives the same morphism as the chosen subdivision.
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

/-- In the strict terminal-block case, the literal shared suffix starting
at the previous explicit cutpoint collapses to the single local morphism of the final explicit
interval. -/
private theorem shared_tuple_cutpoint_terminal_suffix_collapse
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (t : Fin ((m + 1).succ + 1) → I)
    (hn : (m + 1).succ ≠ 0)
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (m + 1).succ, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (sigma : Fin ((m + 1).succ + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last (m + 1).succ) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin ((m + 1).succ + 1), w (sigma j) = t j)
    (hk : sigma (Fin.castSucc (Fin.last (m + 1))) ≠ Fin.last N) :
    let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
    ∃ hterminal_sub :
        Set.range
            (γ.subpath
              (w kPoint)
              (w (Fin.last N))) ⊆
          O (u (Fin.last (m + 1))),
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w kPoint)
          (u := shared_tuple_suffix_labels
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            kPoint)
          (shared_tuple_suffix_subordinate
            γ
            w
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu))
            kPoint) ≍
        local_subpath_morphism O hO hinter S γ
          (w kPoint)
          (w (Fin.last N))
          (u (Fin.last (m + 1)))
          hterminal_sub := by
  dsimp
  let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
  have hterminal_sub :
      Set.range
          (γ.subpath
            (w kPoint)
            (w (Fin.last N))) ⊆
        O (u (Fin.last (m + 1))) := by
    -- The terminal sigma-block is a smaller subpath of the last explicit interval.
    have hleft :
        t (Fin.castSucc (Fin.last (m + 1))) ≤
          w kPoint := by
      simp [kPoint, hsigmaeq (Fin.castSucc (Fin.last (m + 1)))]
    have hmid :
        w kPoint ≤ w (Fin.last N) := by
      exact
        hwmono (by
          simpa [kPoint, hsigma1] using
            hsigmamono (Fin.castSucc_le_succ (Fin.last (m + 1))))
    have hright :
        w (Fin.last N) ≤ t (Fin.last (m + 1).succ) := by
      exact le_of_eq <|
        calc
          w (Fin.last N) = w (sigma (Fin.last (m + 1).succ)) := by rw [hsigma1]
          _ = t (Fin.last (m + 1).succ) := hsigmaeq (Fin.last (m + 1).succ)
    exact
      subpath_range_subset_of_subpath_range_subset γ
        hleft
        hmid
        hright
        (hu (Fin.last (m + 1)))
  have htailLabels :
      shared_tuple_suffix_labels
          (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          kPoint =
        fun _ ↦ u (Fin.last (m + 1)) := by
    -- Every interval in the literal terminal suffix belongs to the last explicit cutpoint block.
    funext q
    let k : Fin N := ⟨kPoint.1 + q.1, by
      have hq : q.1 < N - kPoint.1 := q.is_lt
      omega⟩
    have hk_left :
        sigma (Fin.castSucc (Fin.last (m + 1))) ≤ k.castSucc := by
      -- Every suffix interval starts at or after the cutpoint where the terminal block begins.
      change kPoint.1 ≤ kPoint.1 + q.1
      omega
    have hk_right_last : k.succ ≤ Fin.last N := by
      -- The suffix index bounds force every suffix interval to end before the final shared point.
      change kPoint.1 + q.1 + 1 ≤ N
      have hq : q.1 < N - kPoint.1 := q.is_lt
      omega
    have hk_right :
        k.succ ≤ sigma (Fin.last (m + 1).succ) := by
      -- The last explicit cutpoint is the final shared breakpoint.
      simpa [hsigma1] using hk_right_last
    simpa [shared_tuple_suffix_labels, k, kPoint] using
      shared_tuple_cutpoint_labels_eq_of_between
        (u := u)
        (hn := hn)
        (sigma := sigma)
        (hsigma0 := hsigma0)
        (hsigma1 := hsigma1)
        (hsigmamono := hsigmamono)
        (j := Fin.last (m + 1))
        (k := k)
        hk_left
        hk_right
  have hkPoint_lt : kPoint.1 < N := by
    -- The strict-branch hypothesis says this cutpoint is genuinely before the last shared point.
    have hkPoint_ne : kPoint ≠ Fin.last N := by
      simpa [kPoint] using hk
    have hkPoint_ne_val : kPoint.1 ≠ N := by
      intro h
      apply hkPoint_ne
      ext
      simpa using h
    omega
  have hsuffixNonempty : N - kPoint.1 ≠ 0 := by
    -- A strict terminal suffix contains at least one shared interval.
    omega
  have hsuffixMono :
      Monotone (shared_tuple_suffix_points w kPoint) := by
    intro a b hab
    -- The literal suffix inherits monotonicity from the ambient shared tuple.
    exact hwmono (by
      change kPoint.1 + a.1 ≤ kPoint.1 + b.1
      exact Nat.add_le_add_left hab _)
  have hsuffixStart :
      shared_tuple_suffix_points w kPoint 0 = w kPoint := by
    -- The suffix starts at the chosen cutpoint.
    simp [shared_tuple_suffix_points, kPoint]
  have hsuffixLast :
      shared_tuple_suffix_points w kPoint (Fin.last (N - kPoint.1)) = w (Fin.last N) := by
    -- The suffix ends at the terminal shared breakpoint.
    have hlastIndex :
        (⟨kPoint.1 + (Fin.last (N - kPoint.1)).1, by
          have hq : (Fin.last (N - kPoint.1)).1 < N - kPoint.1 + 1 :=
            (Fin.last (N - kPoint.1)).is_lt
          omega⟩ : Fin (N + 1)) =
          Fin.last N := by
      ext
      simp
      omega
    simpa [shared_tuple_suffix_points] using congrArg w hlastIndex
  have hterminal_sub_suffix :
      Set.range
          (γ.subpath
            (shared_tuple_suffix_points w kPoint 0)
            (shared_tuple_suffix_points w kPoint (Fin.last (N - kPoint.1)))) ⊆
        O (u (Fin.last (m + 1))) := by
    -- The literal suffix endpoints are exactly the ambient terminal sigma-block endpoints.
    rw [hsuffixStart, hsuffixLast]
    exact hterminal_sub
  have hterminal_suffix_sub :
      ∀ q : Fin (N - kPoint.1),
        Set.range
            (γ.subpath
              (shared_tuple_suffix_points w kPoint q.castSucc)
              (shared_tuple_suffix_points w kPoint q.succ)) ⊆
          O (u (Fin.last (m + 1))) := by
    intro q
    have hleft :
        w kPoint ≤ shared_tuple_suffix_points w kPoint q.castSucc := by
      -- Every suffix interval starts to the right of the suffix source.
      exact hsuffixMono (show (0 : Fin (N - kPoint.1 + 1)) ≤ q.castSucc by
        change (0 : ℕ) ≤ q.castSucc.1
        exact Nat.zero_le _)
    have hmid :
        shared_tuple_suffix_points w kPoint q.castSucc ≤
          shared_tuple_suffix_points w kPoint q.succ := by
      -- Consecutive suffix breakpoints remain ordered.
      exact hsuffixMono (Fin.castSucc_le_succ q)
    have hright :
        shared_tuple_suffix_points w kPoint q.succ ≤ w (Fin.last N) := by
      -- Every suffix interval ends before the terminal shared breakpoint.
      rw [← hsuffixLast]
      exact hsuffixMono (Fin.le_last _)
    exact
      subpath_range_subset_of_subpath_range_subset γ
        hleft
        hmid
        hright
        hterminal_sub
  have htailRelabel :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w kPoint)
          (u := shared_tuple_suffix_labels
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            kPoint)
          (shared_tuple_suffix_subordinate
            γ
            w
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu))
            kPoint) ≍
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w kPoint)
          (u := fun _ ↦ u (Fin.last (m + 1)))
          hterminal_suffix_sub := by
    -- Rewrite the canonical cutpoint labels on the suffix to the constant last explicit label.
    exact
      subdivision_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := shared_tuple_suffix_points w kPoint)
        (u := shared_tuple_suffix_labels
          (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          kPoint)
        (u' := fun _ ↦ u (Fin.last (m + 1)))
        (ht := rfl)
        (hu := htailLabels)
  have htailCollapseConst :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w kPoint)
          (u := fun _ ↦ u (Fin.last (m + 1)))
          hterminal_suffix_sub =
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w kPoint 0)
          (shared_tuple_suffix_points w kPoint (Fin.last (N - kPoint.1)))
          (u (Fin.last (m + 1)))
          hterminal_sub_suffix := by
    -- A suffix whose every interval lies in one cover member collapses to one local segment.
    exact
      subdivision_morphism_eq_local_subpath_morphism_of_range_subset
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := shared_tuple_suffix_points w kPoint)
        (u := fun _ ↦ u (Fin.last (m + 1)))
        (hu := hterminal_suffix_sub)
        (hmono := hsuffixMono)
        (hn := hsuffixNonempty)
        (i := u (Fin.last (m + 1)))
        (hsub := hterminal_sub_suffix)
  have htailLocalTransport :
      local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w kPoint 0)
          (shared_tuple_suffix_points w kPoint (Fin.last (N - kPoint.1)))
          (u (Fin.last (m + 1)))
          hterminal_sub_suffix ≍
        local_subpath_morphism O hO hinter S γ
          (w kPoint)
          (w (Fin.last N))
          (u (Fin.last (m + 1)))
          hterminal_sub := by
    -- Replace the literal suffix endpoints by the ambient terminal sigma-block endpoints.
    exact
      local_subpath_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (a := shared_tuple_suffix_points w kPoint 0)
        (a' := w kPoint)
        (b := shared_tuple_suffix_points w kPoint (Fin.last (N - kPoint.1)))
        (b' := w (Fin.last N))
        (i := u (Fin.last (m + 1)))
        (i' := u (Fin.last (m + 1)))
        hsuffixStart
        hsuffixLast
        rfl
        (hsub := hterminal_sub_suffix)
        (hsub' := hterminal_sub)
  refine ⟨hterminal_sub, ?_⟩
  exact htailRelabel.trans (htailCollapseConst.heq.trans htailLocalTransport)

/-- Once the shared tuple is relabelled by cutpoint blocks, every
interval in the literal suffix beginning at the final nonterminal cutpoint carries the last
explicit cover label. -/
private theorem shared_tuple_terminal_suffix_labels_eq_last
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N m : ℕ}
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (hn : (m + 1).succ ≠ 0)
    (sigma : Fin ((m + 1).succ + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last (m + 1).succ) = Fin.last N)
    (hsigmamono : Monotone sigma) :
    let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
    shared_tuple_suffix_labels
        (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
        kPoint =
      fun _ ↦ u (Fin.last (m + 1)) := by
  dsimp
  funext q
  let k : Fin N := ⟨(sigma (Fin.castSucc (Fin.last (m + 1)))).1 + q.1, by
    have hq : q.1 < N - (sigma (Fin.castSucc (Fin.last (m + 1)))).1 := q.is_lt
    omega⟩
  have hk_left :
      sigma (Fin.castSucc (Fin.last (m + 1))) ≤ k.castSucc := by
    -- Every suffix interval starts at or after the cutpoint where the terminal block begins.
    change (sigma (Fin.castSucc (Fin.last (m + 1)))).1 ≤
      (sigma (Fin.castSucc (Fin.last (m + 1)))).1 + q.1
    omega
  have hk_right_last : k.succ ≤ Fin.last N := by
    -- The suffix index bounds force every suffix interval to end before the final shared point.
    change (sigma (Fin.castSucc (Fin.last (m + 1)))).1 + q.1 + 1 ≤ N
    have hq : q.1 < N - (sigma (Fin.castSucc (Fin.last (m + 1)))).1 := q.is_lt
    omega
  have hk_right :
      k.succ ≤ sigma (Fin.last (m + 1).succ) := by
    -- The last explicit cutpoint is the final shared breakpoint.
    simpa [hsigma1] using hk_right_last
  -- The canonical cutpoint block of each suffix interval is therefore the last explicit block.
  simpa [shared_tuple_suffix_labels, k] using
    shared_tuple_cutpoint_labels_eq_of_between
      (u := u)
      (hn := hn)
      (sigma := sigma)
      (hsigma0 := hsigma0)
      (hsigma1 := hsigma1)
      (hsigmamono := hsigmamono)
      (j := Fin.last (m + 1))
      (k := k)
      hk_left
      hk_right

/-- Truncating the shared tuple at the previous explicit cutpoint
repackages the literal shared prefix as the canonical cutpoint-block subdivision of the truncated
explicit prefix. -/
private theorem subdivision_morphism_prefix_transport_to_sigma_truncation
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N m : ℕ}
    (t : Fin ((m + 1).succ + 1) → I)
    (w : Fin (N + 1) → I)
    (hn : (m + 1).succ ≠ 0)
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (sigma : Fin ((m + 1).succ + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last (m + 1).succ) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin ((m + 1).succ + 1), w (sigma j) = t j) :
    let kPoint := sigma (Fin.castSucc (Fin.last (m + 1)))
    let tPrefix : Fin (m.succ + 1) → I := fun q ↦ t q.castSucc
    let uPrefix : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ u q.castSucc
    let v := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono
    ∃ sigmaTrunc : Fin (m.succ + 1) → Fin (kPoint.1 + 1),
      ∃ hsigma0Trunc : sigmaTrunc 0 = 0,
        ∃ hsigma1Trunc : sigmaTrunc (Fin.last m.succ) = Fin.last kPoint.1,
          ∃ hsigmamonoTrunc : Monotone sigmaTrunc,
            ∃ _hsigmaeqTrunc :
                ∀ j : Fin (m.succ + 1),
                  shared_tuple_prefix_points w kPoint (sigmaTrunc j) = tPrefix j,
              shared_tuple_prefix_labels v kPoint =
                shared_tuple_cutpoint_labels
                  uPrefix
                  (by simp)
                  sigmaTrunc
                  hsigma0Trunc
                  hsigma1Trunc
                  hsigmamonoTrunc := by
  let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
  let tPrefix : Fin (m.succ + 1) → I := fun q ↦ t q.castSucc
  let uPrefix : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ u q.castSucc
  let v : Fin N → TopologicalSpace.IsOpenCover.Index O :=
    shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono
  let sigmaTrunc : Fin (m.succ + 1) → Fin (kPoint.1 + 1) := fun q ↦
    ⟨(sigma q.castSucc).1, by
      have hq_le :
          sigma q.castSucc ≤ kPoint := by
        -- Every truncated explicit breakpoint still lies inside the literal shared prefix.
        exact hsigmamono (by
          change q.1 ≤ (Fin.castSucc (Fin.last (m + 1))).1
          simpa using Nat.le_of_lt_succ q.is_lt)
      change (sigma q.castSucc).1 < kPoint.1 + 1
      exact Nat.lt_succ_of_le (by
        simpa [kPoint] using hq_le)⟩
  have hsigma0Trunc : sigmaTrunc 0 = 0 := by
    -- The truncated breakpoint comparison still starts at the initial shared breakpoint.
    ext
    simp [sigmaTrunc, hsigma0]
  have hsigma1Trunc : sigmaTrunc (Fin.last m.succ) = Fin.last kPoint.1 := by
    -- The final truncated explicit breakpoint lands exactly on the truncation point.
    ext
    simp [sigmaTrunc, kPoint]
  have hsigmamonoTrunc : Monotone sigmaTrunc := by
    intro a b hab
    change (sigma a.castSucc).1 ≤ (sigma b.castSucc).1
    have hab' : a.castSucc ≤ b.castSucc := by
      change a.1 ≤ b.1
      exact hab
    simpa using hsigmamono hab'
  have hsigmaeqTrunc :
      ∀ j : Fin (m.succ + 1),
        shared_tuple_prefix_points w kPoint (sigmaTrunc j) = tPrefix j := by
    intro j
    -- Reindexing the literal shared prefix does not change the compared breakpoint values.
    simpa [shared_tuple_prefix_points, sigmaTrunc, tPrefix, kPoint] using hsigmaeq j.castSucc
  have hlabels :
      shared_tuple_prefix_labels v kPoint =
        shared_tuple_cutpoint_labels
          uPrefix
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc := by
    funext q
    let qOrig : Fin N := ⟨q.1, by
      exact Nat.lt_of_lt_of_le q.is_lt (Nat.lt_succ_iff.mp kPoint.is_lt)⟩
    let j :=
      shared_tuple_cutpoint_block
        (by simp)
        sigmaTrunc
        hsigma0Trunc
        hsigma1Trunc
        hsigmamonoTrunc
        q
    have hj :
        sigmaTrunc j.castSucc ≤ q.castSucc ∧
          q.succ ≤ sigmaTrunc j.succ := by
      -- The truncated canonical cutpoint block records the same consecutive prefix bounds.
      simpa [j] using
        shared_tuple_cutpoint_block_spec
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc
          q
    have horig :
        shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono qOrig = j.castSucc := by
      -- Those same bounds identify the original cutpoint block as the cast-successor of the
      -- truncated one.
      apply
        shared_tuple_cutpoint_block_eq_of_between
          (hn := hn)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
      · exact hj.1
      · exact hj.2
    -- After translating the prefix interval index back to the ambient shared tuple, both
    -- canonical label assignments are literally the same.
    simp [shared_tuple_prefix_labels, shared_tuple_cutpoint_labels, v, uPrefix, qOrig, j, horig]
  exact ⟨sigmaTrunc, hsigma0Trunc, hsigma1Trunc, hsigmamonoTrunc, hsigmaeqTrunc, hlabels⟩

/-- After transporting the explicit prefix data to `sigmaTrunc`, the
canonical cutpoint-block labels on the literal shared prefix ambient tuple are subordinate. -/
private theorem shared_tuple_prefix_transport_cutpoint_block_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (t : Fin ((m + 1).succ + 1) → I)
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (m + 1).succ, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (kPoint : Fin (N + 1))
    (sigmaTrunc : Fin (m.succ + 1) → Fin (kPoint.1 + 1))
    (hsigma0Trunc : sigmaTrunc 0 = 0)
    (hsigma1Trunc : sigmaTrunc (Fin.last m.succ) = Fin.last kPoint.1)
    (hsigmamonoTrunc : Monotone sigmaTrunc)
    (hsigmaeqTrunc :
      ∀ j : Fin (m.succ + 1),
        shared_tuple_prefix_points w kPoint (sigmaTrunc j) = (fun q ↦ t q.castSucc) j) :
    ∀ q : Fin kPoint.1,
      Set.range
          (γ.subpath
            (shared_tuple_prefix_points w kPoint q.castSucc)
            (shared_tuple_prefix_points w kPoint q.succ)) ⊆
        O (shared_tuple_cutpoint_labels
          (fun r : Fin m.succ ↦ u r.castSucc)
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc
          q) := by
  -- This is exactly the canonical cutpoint-block subordinacy theorem applied to the literal shared
  -- prefix ambient tuple and the transported explicit prefix breakpoints.
  exact
    shared_tuple_cutpoint_block_subordinate
      (γ := γ)
      (t := fun q : Fin (m.succ + 1) ↦ t q.castSucc)
      (w := shared_tuple_prefix_points w kPoint)
      (hn := by simp)
      (sigma := sigmaTrunc)
      (hsigma0 := hsigma0Trunc)
      (hsigma1 := hsigma1Trunc)
      (hsigmamono := hsigmamonoTrunc)
      (hsigmaeq := hsigmaeqTrunc)
      (hwmono := shared_tuple_prefix_points_monotone w hwmono kPoint)
      (u := fun r : Fin m.succ ↦ u r.castSucc)
      (hu := fun r : Fin m.succ ↦ hu r.castSucc)

/-- The literal shared prefix ambient tuple equipped with its
transported canonical cutpoint labels collapses to the transported explicit prefix
subdivision. -/
private theorem shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit_core_base
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (kPoint : Fin (N + 1))
    (tPrefix : Fin 2 → I)
    (uPrefix : Fin 1 → TopologicalSpace.IsOpenCover.Index O)
    (huPrefix :
      ∀ q : Fin 1, Set.range (γ.subpath (tPrefix q.castSucc) (tPrefix q.succ)) ⊆ O (uPrefix q))
    (sigmaTrunc : Fin 2 → Fin (kPoint.1 + 1))
    (hsigma0Trunc : sigmaTrunc 0 = 0)
    (hsigma1Trunc : sigmaTrunc (Fin.last 1) = Fin.last kPoint.1)
    (hsigmamonoTrunc : Monotone sigmaTrunc)
    (hsigmaeqTrunc :
      ∀ j : Fin 2,
        shared_tuple_prefix_points w kPoint (sigmaTrunc j) = tPrefix j)
    (hcanonical_sub :
      ∀ q : Fin kPoint.1,
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points w kPoint q.castSucc)
              (shared_tuple_prefix_points w kPoint q.succ)) ⊆
          O (shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc
            q)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w kPoint)
        (u := shared_tuple_cutpoint_labels
          uPrefix
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc)
        hcanonical_sub ≍
      subdivision_morphism O hO hinter S γ
        (t := tPrefix)
        (u := uPrefix)
        huPrefix := by
  have hstart :
      shared_tuple_prefix_points w kPoint 0 =
        tPrefix (Fin.castSucc (Fin.last 0)) := by
    -- The transported explicit prefix still starts at the initial shared breakpoint.
    simpa [hsigma0Trunc] using hsigmaeqTrunc 0
  have hend_raw :
      shared_tuple_prefix_points w kPoint (sigmaTrunc (Fin.last 1)) =
        tPrefix (Fin.last 0).succ := by
    -- The transported explicit terminal breakpoint is recorded by the last value of
    -- `sigmaTrunc`.
    simpa using hsigmaeqTrunc (Fin.last 1)
  by_cases hkPoint : kPoint.1 = 0
  · have hlast0 : (Fin.last kPoint.1 : Fin (kPoint.1 + 1)) = 0 := by
      simp [hkPoint]
    have hkPoint_eq : kPoint = 0 := by
      ext
      simpa using hkPoint
    have hend0 :
        shared_tuple_prefix_points w kPoint 0 =
          tPrefix (Fin.last 0).succ := by
      -- In the degenerate prefix case, the transported terminal breakpoint is the initial one.
      calc
        shared_tuple_prefix_points w kPoint 0 =
            shared_tuple_prefix_points w kPoint (Fin.last kPoint.1) := by rw [hlast0]
        _ = tPrefix (Fin.last 0).succ := by
          rw [← hsigma1Trunc]
          exact hend_raw
    have hsigma_same :
        sigmaTrunc (Fin.castSucc (Fin.last 0)) = sigmaTrunc (Fin.last 0).succ := by
      calc
        sigmaTrunc (Fin.castSucc (Fin.last 0)) = 0 := hsigma0Trunc
        _ = Fin.last kPoint.1 := by simp [hlast0]
        _ = sigmaTrunc (Fin.last 0).succ := hsigma1Trunc.symm
    have hdeg :
        tPrefix (Fin.castSucc (Fin.last 0)) = tPrefix (Fin.last 0).succ := by
      -- If the two transported cutpoints coincide, the unique explicit interval is degenerate.
      exact
        explicit_interval_eq_of_sigma_eq
          tPrefix
          (shared_tuple_prefix_points w kPoint)
          sigmaTrunc
          hsigmaeqTrunc
          (Fin.last 0)
          hsigma_same
    have hmem :
        γ (shared_tuple_prefix_points w kPoint 0) ∈ O (uPrefix (Fin.last 0)) := by
      -- The degenerate explicit interval still lies in its chosen cover member.
      rw [hstart]
      exact
        subpath_source_mem_of_range_subset γ
          (tPrefix (Fin.castSucc (Fin.last 0)))
          (tPrefix (Fin.last 0).succ)
          (huPrefix (Fin.last 0))
    have hsub :
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points w kPoint 0)
              (shared_tuple_prefix_points w kPoint 0)) ⊆
          O (uPrefix (Fin.last 0)) := by
      -- Once the shared prefix has no intervals, its unique point is still in the explicit cover
      -- member.
      intro z hz
      rcases hz with ⟨s, rfl⟩
      simpa [Path.subpath_self] using hmem
    have hw :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w kPoint)
            (u := shared_tuple_cutpoint_labels
              uPrefix
              (by simp)
              sigmaTrunc
              hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc)
            hcanonical_sub ≍
          𝟙 (chosen_cover_object O hO S
            (γ (shared_tuple_prefix_points w kPoint 0))) := by
      -- A literal shared prefix with no intervals contributes the identity.
      cases hkPoint_eq
      rfl
    have ht :
        subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            huPrefix =
          local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last 0)))
            (tPrefix (Fin.last 0).succ)
            (uPrefix (Fin.last 0))
            (huPrefix (Fin.last 0)) := by
      -- A one-interval explicit subdivision is already its unique local segment.
      simp [subdivision_morphism]
    have hlocal :
        local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last 0)))
            (tPrefix (Fin.last 0).succ)
            (uPrefix (Fin.last 0))
            (huPrefix (Fin.last 0)) ≍
          local_subpath_morphism O hO hinter S γ
            (shared_tuple_prefix_points w kPoint 0)
            (shared_tuple_prefix_points w kPoint 0)
            (uPrefix (Fin.last 0))
            hsub := by
      -- Both endpoint pairs collapse to the same degenerate shared-prefix point.
      exact
        local_subpath_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := tPrefix (Fin.castSucc (Fin.last 0)))
          (a' := shared_tuple_prefix_points w kPoint 0)
          (b := tPrefix (Fin.last 0).succ)
          (b' := shared_tuple_prefix_points w kPoint 0)
          (i := uPrefix (Fin.last 0))
          (i' := uPrefix (Fin.last 0))
          hstart.symm
          (hdeg.symm.trans hstart.symm)
          rfl
          (hsub := huPrefix (Fin.last 0))
          (hsub' := hsub)
    have hlocal_id :
        local_subpath_morphism O hO hinter S γ
            (shared_tuple_prefix_points w kPoint 0)
            (shared_tuple_prefix_points w kPoint 0)
            (uPrefix (Fin.last 0))
            hsub =
          𝟙 (chosen_cover_object O hO S
            (γ (shared_tuple_prefix_points w kPoint 0))) := by
      -- A local segment with identical endpoints is the identity.
      exact
        local_subpath_morphism_eq_id_of_eq_endpoints
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := shared_tuple_prefix_points w kPoint 0)
          (i := uPrefix (Fin.last 0))
          (hsub := hsub)
    exact hw.trans (hlocal_id.heq.symm.trans (hlocal.symm.trans ht.heq.symm))
  · have hsub :
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points w kPoint 0)
              (shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))) ⊆
          O (uPrefix (Fin.last 0)) := by
      -- The whole literal shared prefix has the same endpoints as the unique explicit interval.
      intro z hz
      rcases hz with ⟨s, rfl⟩
      exact
        (huPrefix (Fin.last 0)) ⟨s, by
          change
            γ.subpath
                (tPrefix (Fin.castSucc (Fin.last 0)))
                (tPrefix (Fin.last 0).succ) s =
              γ.subpath
                (shared_tuple_prefix_points w kPoint 0)
                (shared_tuple_prefix_points w kPoint (Fin.last kPoint.1)) s
          have hend :
              shared_tuple_prefix_points w kPoint (Fin.last kPoint.1) =
                tPrefix (Fin.last 0).succ := by
            rw [← hsigma1Trunc]
            exact hend_raw
          rw [← hstart, ← hend]⟩
    have hwcollapse :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w kPoint)
            (u := shared_tuple_cutpoint_labels
              uPrefix
              (by simp)
              sigmaTrunc
              hsigma0Trunc
              hsigma1Trunc
              hsigmamonoTrunc)
            hcanonical_sub =
          local_subpath_morphism O hO hinter S γ
            (shared_tuple_prefix_points w kPoint 0)
            (shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))
            (uPrefix (Fin.last 0))
            hsub := by
      -- When the explicit prefix has one interval, the whole shared prefix stays in that same
      -- cover member and collapses to one local segment.
      exact
        subdivision_morphism_eq_local_subpath_morphism_of_range_subset
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (t := shared_tuple_prefix_points w kPoint)
          (u := shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc)
          (hu := hcanonical_sub)
          (hmono := shared_tuple_prefix_points_monotone w hwmono kPoint)
          (hn := hkPoint)
          (i := uPrefix (Fin.last 0))
          (hsub := hsub)
    have hlocal :
        local_subpath_morphism O hO hinter S γ
            (shared_tuple_prefix_points w kPoint 0)
            (shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))
            (uPrefix (Fin.last 0))
            hsub ≍
          local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last 0)))
            (tPrefix (Fin.last 0).succ)
            (uPrefix (Fin.last 0))
            (huPrefix (Fin.last 0)) := by
      -- The shared prefix and the explicit interval have the same global endpoints.
      have hend :
          shared_tuple_prefix_points w kPoint (Fin.last kPoint.1) =
            tPrefix (Fin.last 0).succ := by
        rw [← hsigma1Trunc]
        exact hend_raw
      exact
        local_subpath_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := shared_tuple_prefix_points w kPoint 0)
          (a' := tPrefix (Fin.castSucc (Fin.last 0)))
          (b := shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))
          (b' := tPrefix (Fin.last 0).succ)
          (i := uPrefix (Fin.last 0))
          (i' := uPrefix (Fin.last 0))
          hstart
          hend
          rfl
          (hsub := hsub)
          (hsub' := huPrefix (Fin.last 0))
    have ht :
        subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            huPrefix =
          local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last 0)))
            (tPrefix (Fin.last 0).succ)
            (uPrefix (Fin.last 0))
            (huPrefix (Fin.last 0)) := by
      -- A one-interval explicit subdivision is already its unique local segment.
      simp [subdivision_morphism]
    exact hwcollapse.heq.trans (hlocal.trans ht.heq.symm)

/-- Transporting the explicit prefix data on the literal shared prefix
ending at `kPoint` one step further to the previous explicit cutpoint packages the exact recursive
comparison data needed in the successor step. -/
private theorem shared_tuple_prefix_transport_to_previous_cutpoint
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (kPoint : Fin (N + 1))
    (tPrefix : Fin ((m + 1).succ + 1) → I)
    (uPrefix : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (sigmaTrunc : Fin ((m + 1).succ + 1) → Fin (kPoint.1 + 1))
    (hsigma0Trunc : sigmaTrunc 0 = 0)
    (hsigma1Trunc : sigmaTrunc (Fin.last (m + 1).succ) = Fin.last kPoint.1)
    (hsigmamonoTrunc : Monotone sigmaTrunc)
    (hsigmaeqTrunc :
      ∀ j : Fin ((m + 1).succ + 1),
        shared_tuple_prefix_points w kPoint (sigmaTrunc j) = tPrefix j) :
    let kPrev : Fin (kPoint.1 + 1) := sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))
    let tTrunc : Fin (m.succ + 1) → I := fun q ↦ tPrefix q.castSucc
    let uTrunc : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ uPrefix q.castSucc
    let v :=
      shared_tuple_cutpoint_labels
        uPrefix
        (by simp)
        sigmaTrunc
        hsigma0Trunc
        hsigma1Trunc
        hsigmamonoTrunc
    ∃ sigmaPrev : Fin (m.succ + 1) → Fin (kPrev.1 + 1),
      ∃ hsigma0Prev : sigmaPrev 0 = 0,
        ∃ hsigma1Prev : sigmaPrev (Fin.last m.succ) = Fin.last kPrev.1,
          ∃ hsigmamonoPrev : Monotone sigmaPrev,
            ∃ _hsigmaeqPrev :
                ∀ j : Fin (m.succ + 1),
                  shared_tuple_prefix_points
                      (shared_tuple_prefix_points w kPoint)
                      kPrev
                      (sigmaPrev j) =
                    tTrunc j,
              shared_tuple_prefix_labels v kPrev =
                shared_tuple_cutpoint_labels
                  uTrunc
                  (by simp)
                  sigmaPrev
                  hsigma0Prev
                  hsigma1Prev
                  hsigmamonoPrev := by
  -- Reapply the prefix-transport theorem inside the literal shared prefix ending at `kPoint`.
  dsimp
  simpa using
    subdivision_morphism_prefix_transport_to_sigma_truncation
      (t := tPrefix)
      (w := shared_tuple_prefix_points w kPoint)
      (hn := by simp)
      (u := uPrefix)
      (sigma := sigmaTrunc)
      (hsigma0 := hsigma0Trunc)
      (hsigma1 := hsigma1Trunc)
      (hsigmamono := hsigmamonoTrunc)
      (hsigmaeq := hsigmaeqTrunc)

/-- The literal shared prefix ambient tuple equipped with its
transported canonical cutpoint labels collapses to the transported explicit prefix
subdivision. -/
private theorem shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit_core_succ_step
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (kPoint : Fin (N + 1))
    (tPrefix : Fin ((m + 1).succ + 1) → I)
    (uPrefix : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (huPrefix :
      ∀ q : Fin (m + 1).succ,
        Set.range (γ.subpath (tPrefix q.castSucc) (tPrefix q.succ)) ⊆ O (uPrefix q))
    (sigmaTrunc : Fin ((m + 1).succ + 1) → Fin (kPoint.1 + 1))
    (hsigma0Trunc : sigmaTrunc 0 = 0)
    (hsigma1Trunc : sigmaTrunc (Fin.last (m + 1).succ) = Fin.last kPoint.1)
    (hsigmamonoTrunc : Monotone sigmaTrunc)
    (hsigmaeqTrunc :
      ∀ j : Fin ((m + 1).succ + 1),
        shared_tuple_prefix_points w kPoint (sigmaTrunc j) = tPrefix j)
    (hcanonical_sub :
      ∀ q : Fin kPoint.1,
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points w kPoint q.castSucc)
              (shared_tuple_prefix_points w kPoint q.succ)) ⊆
          O (shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc
            q))
    (sigmaPrev :
      Fin (m.succ + 1) →
        Fin ((sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))).1 + 1))
    (hsigma0Prev : sigmaPrev 0 = 0)
    (hsigma1Prev :
      sigmaPrev (Fin.last m.succ) =
        Fin.last (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))).1)
    (hsigmamonoPrev : Monotone sigmaPrev)
    (hsigmaeqPrev :
      ∀ j : Fin (m.succ + 1),
        shared_tuple_prefix_points
            (shared_tuple_prefix_points w kPoint)
            (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))
            (sigmaPrev j) =
          (fun q ↦ tPrefix q.castSucc) j)
    (hlabelsPrev :
      shared_tuple_prefix_labels
          (shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc)
          (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))) =
        shared_tuple_cutpoint_labels
          (fun q : Fin m.succ ↦ uPrefix q.castSucc)
          (by simp)
          sigmaPrev
          hsigma0Prev
          hsigma1Prev
          hsigmamonoPrev)
    (hcanonical_sub_prev :
      ∀ q : Fin (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))).1,
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points
                (shared_tuple_prefix_points w kPoint)
                (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))
                q.castSucc)
              (shared_tuple_prefix_points
                (shared_tuple_prefix_points w kPoint)
                (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))
                q.succ)) ⊆
          O (shared_tuple_cutpoint_labels
            (fun q : Fin m.succ ↦ uPrefix q.castSucc)
            (by simp)
            sigmaPrev
            hsigma0Prev
            hsigma1Prev
            hsigmamonoPrev
            q))
    (hprevCollapse :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points
            (shared_tuple_prefix_points w kPoint)
            (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
          (u := shared_tuple_cutpoint_labels
            (fun q : Fin m.succ ↦ uPrefix q.castSucc)
            (by simp)
            sigmaPrev
            hsigma0Prev
            hsigma1Prev
            hsigmamonoPrev)
          hcanonical_sub_prev ≍
        subdivision_morphism O hO hinter S γ
          (t := fun q ↦ tPrefix q.castSucc)
          (u := fun q ↦ uPrefix q.castSucc)
          (fun q : Fin m.succ ↦ huPrefix q.castSucc)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w kPoint)
        (u := shared_tuple_cutpoint_labels
          uPrefix
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc)
        hcanonical_sub ≍
      subdivision_morphism O hO hinter S γ
        (t := tPrefix)
        (u := uPrefix)
        huPrefix := by
  let kPrev : Fin (kPoint.1 + 1) := sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))
  let tTrunc : Fin (m.succ + 1) → I := fun q ↦ tPrefix q.castSucc
  let uTrunc : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ uPrefix q.castSucc
  by_cases hk : kPrev = Fin.last kPoint.1
  · dsimp [kPrev] at hk
    have hnlen : kPoint.1 = (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))).1 := by
      -- The predecessor cutpoint has the same index as the ambient terminal point.
      simpa using congrArg Fin.val hk.symm
    have hpointsCast :
        shared_tuple_prefix_points w kPoint =
          fun q ↦
            shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))
              (Fin.cast (congrArg Nat.succ hnlen) q) := by
      -- After transporting the terminal-prefix length, both breakpoint tuples are literally the
      -- same.
      funext q
      simp [shared_tuple_prefix_points, ]
    have hlabelsCast :
        shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc =
          fun q ↦
            shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))
              (Fin.cast hnlen q) := by
      -- The terminal literal prefix labels are just the ambient labels read through the length
      -- transport.
      funext q
      simp [shared_tuple_prefix_labels, ]
    have hshared :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w kPoint)
            (u := shared_tuple_cutpoint_labels
              uPrefix
              (by simp)
              sigmaTrunc
              hsigma0Trunc
              hsigma1Trunc
              hsigmamonoTrunc)
            hcanonical_sub ≍
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
            (u := shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
            (shared_tuple_prefix_subordinate
              γ
              (shared_tuple_prefix_points w kPoint)
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              hcanonical_sub
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))) := by
      -- The ambient prefix differs from the terminal predecessor model only by the length
      -- transport encoded by `hnlen`.
      exact
        subdivision_morphism_heq_of_cast_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          hnlen
          (ht := hpointsCast)
          (hu := hlabelsCast)
    have hprefixLabelsHeq :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
            (u := shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
            (shared_tuple_prefix_subordinate
              γ
              (shared_tuple_prefix_points w kPoint)
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              hcanonical_sub
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1))))) ≍
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
            (u := shared_tuple_cutpoint_labels
              uTrunc
              (by simp)
              sigmaPrev
              hsigma0Prev
              hsigma1Prev
              hsigmamonoPrev)
            hcanonical_sub_prev := by
      -- The transported predecessor data differ only by the relabeling recorded in
      -- `hlabelsPrev`.
      exact
        subdivision_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (ht := rfl)
          (hu := hlabelsPrev)
    have hsigma_same :
        sigmaTrunc (Fin.castSucc (Fin.last (m + 1))) =
          sigmaTrunc ((Fin.last (m + 1)).succ) := by
      -- In the degenerate branch, the last explicit interval has identical sigma endpoints.
      calc
        sigmaTrunc (Fin.castSucc (Fin.last (m + 1))) = Fin.last kPoint.1 := hk
        _ = sigmaTrunc ((Fin.last (m + 1)).succ) := hsigma1Trunc.symm
    have hdeg :
        tPrefix (Fin.castSucc (Fin.last (m + 1))) =
          tPrefix ((Fin.last (m + 1)).succ) := by
      -- So the deleted final explicit interval contributes only an identity morphism.
      exact
        explicit_interval_eq_of_sigma_eq
          tPrefix
          (shared_tuple_prefix_points w kPoint)
          sigmaTrunc
          hsigmaeqTrunc
          (Fin.last (m + 1))
          hsigma_same
    have hconst_sub :
        Set.range
            (γ.subpath
              (tPrefix (Fin.castSucc (Fin.last (m + 1))))
              (tPrefix (Fin.castSucc (Fin.last (m + 1))))) ⊆
          O (uPrefix (Fin.last (m + 1))) := by
      -- Rewriting the constant last interval by `hdeg` recovers the original explicit cover
      -- containment.
      intro z hz
      have hz' :
          z ∈ Set.range
            (γ.subpath
              (tPrefix (Fin.castSucc (Fin.last (m + 1))))
              (tPrefix ((Fin.last (m + 1)).succ))) := by
        rcases hz with ⟨s, rfl⟩
        refine ⟨s, ?_⟩
        rw [hdeg]
      exact huPrefix (Fin.last (m + 1)) hz'
    have hlast_heq :
        local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (tPrefix ((Fin.last (m + 1)).succ))
            (uPrefix (Fin.last (m + 1)))
            (huPrefix (Fin.last (m + 1))) ≍
          local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (uPrefix (Fin.last (m + 1)))
            hconst_sub := by
      -- Replace the final target by the equal source so the last explicit factor becomes
      -- constant.
      exact
        local_subpath_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := tPrefix (Fin.castSucc (Fin.last (m + 1))))
          (a' := tPrefix (Fin.castSucc (Fin.last (m + 1))))
          (b := tPrefix ((Fin.last (m + 1)).succ))
          (b' := tPrefix (Fin.castSucc (Fin.last (m + 1))))
          (i := uPrefix (Fin.last (m + 1)))
          (i' := uPrefix (Fin.last (m + 1)))
          rfl
          hdeg.symm
          rfl
          (hsub := huPrefix (Fin.last (m + 1)))
          (hsub' := hconst_sub)
    have hlast_id :
        local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (uPrefix (Fin.last (m + 1)))
            hconst_sub =
          𝟙 (chosen_cover_object O hO S
            (γ (tPrefix (Fin.castSucc (Fin.last (m + 1)))))) := by
      -- A local segment with identical endpoints is the identity.
      exact
        local_subpath_morphism_eq_id_of_eq_endpoints
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := tPrefix (Fin.castSucc (Fin.last (m + 1))))
          (i := uPrefix (Fin.last (m + 1)))
          (hsub := hconst_sub)
    have hobj_last :
        chosen_cover_object O hO S
            (γ (tPrefix (Fin.castSucc (Fin.last (m + 1))))) =
          chosen_cover_object O hO S
            (γ (tPrefix ((Fin.last (m + 1)).succ))) := by
      -- The chosen endpoint objects agree because the deleted terminal interval is degenerate.
      exact congrArg (chosen_cover_object O hO S) (congrArg γ hdeg)
    have htail_heq :
        local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (tPrefix ((Fin.last (m + 1)).succ))
            (uPrefix (Fin.last (m + 1)))
            (huPrefix (Fin.last (m + 1))) ≍
          𝟙 (chosen_cover_object O hO S
            (γ (tPrefix (Fin.castSucc (Fin.last (m + 1)))))) := by
      -- Keep the deleted last interval as a heterogeneous identity for the final `comp_id`
      -- normalization.
      exact hlast_heq.trans hlast_id.heq
    have hcomp_heq :
        subdivision_morphism O hO hinter S γ
            (t := tTrunc)
            (u := uTrunc)
            (fun q : Fin m.succ ↦ huPrefix q.castSucc) ≫
          local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.castSucc (Fin.last (m + 1))))
            (tPrefix ((Fin.last (m + 1)).succ))
            (uPrefix (Fin.last (m + 1)))
            (huPrefix (Fin.last (m + 1))) ≍
          subdivision_morphism O hO hinter S γ
            (t := tTrunc)
            (u := uTrunc)
            (fun q : Fin m.succ ↦ huPrefix q.castSucc) := by
      have hcomp_to_id :
          subdivision_morphism O hO hinter S γ
              (t := tTrunc)
              (u := uTrunc)
              (fun q : Fin m.succ ↦ huPrefix q.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (tPrefix (Fin.castSucc (Fin.last (m + 1))))
              (tPrefix ((Fin.last (m + 1)).succ))
              (uPrefix (Fin.last (m + 1)))
              (huPrefix (Fin.last (m + 1))) ≍
          subdivision_morphism O hO hinter S γ
              (t := tTrunc)
              (u := uTrunc)
              (fun q : Fin m.succ ↦ huPrefix q.castSucc) ≫
            𝟙 (chosen_cover_object O hO S
              (γ (tPrefix (Fin.castSucc (Fin.last (m + 1)))))) := by
        -- Compose the predecessor collapse with the heterogeneous identity description of the
        -- deleted last interval.
        exact CategoryTheory.heq_comp rfl rfl hobj_last.symm HEq.rfl htail_heq
      -- Removing the final identity factor leaves the predecessor composite unchanged.
      exact hcomp_to_id.trans
        (CategoryTheory.Category.comp_id
          (subdivision_morphism O hO hinter S γ
            (t := tTrunc)
            (u := uTrunc)
            (fun q : Fin m.succ ↦ huPrefix q.castSucc))).heq
    have hfull_explicit :
        subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            huPrefix ≍
          subdivision_morphism O hO hinter S γ
            (t := tTrunc)
            (u := uTrunc)
            (fun q : Fin m.succ ↦ huPrefix q.castSucc) := by
      -- One unfold of the explicit prefix subdivision isolates the final degenerate interval.
      exact
        (rfl :
          subdivision_morphism O hO hinter S γ
              (t := tPrefix)
              (u := uPrefix)
              huPrefix =
            subdivision_morphism O hO hinter S γ
                (t := tTrunc)
                (u := uTrunc)
                (fun q : Fin m.succ ↦ huPrefix q.castSucc) ≫
              local_subpath_morphism O hO hinter S γ
                (tPrefix (Fin.castSucc (Fin.last (m + 1))))
                (tPrefix ((Fin.last (m + 1)).succ))
                (uPrefix (Fin.last (m + 1)))
                (huPrefix (Fin.last (m + 1)))).heq.trans hcomp_heq
    have hprevCollapse' :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              (sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))))
            (u := shared_tuple_cutpoint_labels
              uTrunc
              (by simp)
              sigmaPrev
              hsigma0Prev
              hsigma1Prev
              hsigmamonoPrev)
            hcanonical_sub_prev ≍
          subdivision_morphism O hO hinter S γ
            (t := tTrunc)
            (u := uTrunc)
            (fun q : Fin m.succ ↦ huPrefix q.castSucc) := by
      -- Rewrite the predecessor collapse to the literal terminal-prefix model.
      exact hprevCollapse
    exact hshared.trans (hprefixLabelsHeq.trans (hprevCollapse'.trans hfull_explicit.symm))
  · have hreassembly :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w kPoint)
            (u := shared_tuple_cutpoint_labels
              uPrefix
              (by simp)
              sigmaTrunc
              hsigma0Trunc
              hsigma1Trunc
              hsigmamonoTrunc)
            hcanonical_sub ≍
          subdivision_morphism O hO hinter S γ
              (t := shared_tuple_prefix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev)
              (u := shared_tuple_prefix_labels
                (shared_tuple_cutpoint_labels
                  uPrefix
                  (by simp)
                  sigmaTrunc
                  hsigma0Trunc
                  hsigma1Trunc
                  hsigmamonoTrunc)
                kPrev)
              (shared_tuple_prefix_subordinate
                γ
                (shared_tuple_prefix_points w kPoint)
                (shared_tuple_cutpoint_labels
                  uPrefix
                  (by simp)
                  sigmaTrunc
                  hsigma0Trunc
                  hsigma1Trunc
                  hsigmamonoTrunc)
                hcanonical_sub
                kPrev) ≫
            subdivision_morphism O hO hinter S γ
              (t := shared_tuple_suffix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev)
              (u := shared_tuple_suffix_labels
                (shared_tuple_cutpoint_labels
                  uPrefix
                  (by simp)
                  sigmaTrunc
                  hsigma0Trunc
                  hsigma1Trunc
                  hsigmamonoTrunc)
                kPrev)
              (shared_tuple_suffix_subordinate
                γ
                (shared_tuple_prefix_points w kPoint)
                (shared_tuple_cutpoint_labels
                  uPrefix
                  (by simp)
                  sigmaTrunc
                  hsigma0Trunc
                  hsigma1Trunc
                  hsigmamonoTrunc)
                hcanonical_sub
                kPrev) := by
      -- The ambient prefix factors at the previous explicit cutpoint into predecessor prefix and
      -- terminal shared suffix.
      exact
        subdivision_morphism_literal_nonterminal_cutpoint_reassembly_heq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := shared_tuple_prefix_points w kPoint)
          (v := shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc)
          (hv := hcanonical_sub)
          (kPoint := kPrev)
          hk
    have hprefixLabelsHeq :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              kPrev)
            (u := shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              kPrev)
            (shared_tuple_prefix_subordinate
              γ
              (shared_tuple_prefix_points w kPoint)
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              hcanonical_sub
              kPrev) ≍
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              kPrev)
            (u := shared_tuple_cutpoint_labels
              uTrunc
              (by simp)
              sigmaPrev
              hsigma0Prev
              hsigma1Prev
              hsigmamonoPrev)
            hcanonical_sub_prev := by
      -- The transported predecessor tuple differs from the literal predecessor prefix only by the
      -- relabeling encoded in `hlabelsPrev`.
      exact
        subdivision_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (ht := rfl)
          (hu := hlabelsPrev)
    obtain ⟨hterminal_sub, htailCollapse⟩ :=
      shared_tuple_cutpoint_terminal_suffix_collapse
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (w := shared_tuple_prefix_points w kPoint)
        (hwmono := shared_tuple_prefix_points_monotone w hwmono kPoint)
        (t := tPrefix)
        (hn := by simp)
        (u := uPrefix)
        (hu := huPrefix)
        (sigma := sigmaTrunc)
        (hsigma0 := hsigma0Trunc)
        (hsigma1 := hsigma1Trunc)
        (hsigmamono := hsigmamonoTrunc)
        (hsigmaeq := hsigmaeqTrunc)
        hk
    have hkPrev_eq :
        shared_tuple_prefix_points w kPoint kPrev =
          tTrunc (Fin.last m.succ) := by
      -- The previous explicit cutpoint is the endpoint of the truncated explicit prefix.
      simpa [kPrev, tTrunc] using hsigmaeqTrunc (Fin.castSucc (Fin.last (m + 1)))
    have hlast_eq :
        shared_tuple_prefix_points w kPoint (Fin.last kPoint.1) =
          tPrefix (Fin.last (m + 1).succ) := by
      -- The ambient prefix endpoint is the final explicit breakpoint.
      rw [← hsigma1Trunc]
      simpa using hsigmaeqTrunc (Fin.last (m + 1).succ)
    have htailTransport :
        local_subpath_morphism O hO hinter S γ
            (shared_tuple_prefix_points w kPoint kPrev)
            (shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))
            (uPrefix (Fin.last (m + 1)))
            hterminal_sub ≍
          local_subpath_morphism O hO hinter S γ
            (tTrunc (Fin.last m.succ))
            (tPrefix (Fin.last (m + 1).succ))
            (uPrefix (Fin.last (m + 1)))
            (huPrefix (Fin.last (m + 1))) := by
      -- Normalize the terminal shared suffix back to the last explicit interval.
      exact
        local_subpath_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := shared_tuple_prefix_points w kPoint kPrev)
          (a' := tTrunc (Fin.last m.succ))
          (b := shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))
          (b' := tPrefix (Fin.last (m + 1).succ))
          (i := uPrefix (Fin.last (m + 1)))
          (i' := uPrefix (Fin.last (m + 1)))
          hkPrev_eq
          hlast_eq
          rfl
          (hsub := hterminal_sub)
          (hsub' := huPrefix (Fin.last (m + 1)))
    have hsource :
        chosen_cover_object O hO S
            (γ
              (shared_tuple_prefix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev
                0)) =
          chosen_cover_object O hO S
            (γ (tTrunc 0)) := by
      -- The predecessor prefix still starts at the initial explicit breakpoint.
      simpa [tTrunc, hsigma0Prev] using
        congrArg
          (fun z : I ↦ chosen_cover_object O hO S (γ z))
          (hsigmaeqPrev 0)
    have hmid :
        chosen_cover_object O hO S
            (γ
              (shared_tuple_prefix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev
                (Fin.last kPrev.1))) =
          chosen_cover_object O hO S
            (γ (tTrunc (Fin.last m.succ))) := by
      -- The predecessor prefix endpoint is the previous explicit cutpoint.
      simpa [tTrunc, hsigma1Prev] using
        congrArg
          (fun z : I ↦ chosen_cover_object O hO S (γ z))
          (hsigmaeqPrev (Fin.last m.succ))
    have htarget :
        chosen_cover_object O hO S
            (γ
              (shared_tuple_suffix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev
                (Fin.last (kPoint.1 - kPrev.1)))) =
          chosen_cover_object O hO S
            (γ (tPrefix (Fin.last (m + 1).succ))) := by
      have hsuffixLast :
          shared_tuple_suffix_points
              (shared_tuple_prefix_points w kPoint)
              kPrev
              (Fin.last (kPoint.1 - kPrev.1)) =
            shared_tuple_prefix_points w kPoint (Fin.last kPoint.1) := by
        -- The terminal shared suffix of the ambient prefix ends at the ambient prefix endpoint.
        have hlastIndex :
            (⟨kPrev.1 + (Fin.last (kPoint.1 - kPrev.1)).1, by
              have hq : (Fin.last (kPoint.1 - kPrev.1)).1 < kPoint.1 - kPrev.1 + 1 :=
                (Fin.last (kPoint.1 - kPrev.1)).is_lt
              omega⟩ : Fin (kPoint.1 + 1)) =
              Fin.last kPoint.1 := by
          ext
          simp
          omega
        simpa [shared_tuple_suffix_points] using
          congrArg (shared_tuple_prefix_points w kPoint) hlastIndex
      calc
        chosen_cover_object O hO S
            (γ
              (shared_tuple_suffix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev
                (Fin.last (kPoint.1 - kPrev.1)))) =
          chosen_cover_object O hO S
            (γ (shared_tuple_prefix_points w kPoint (Fin.last kPoint.1))) := by
              rw [hsuffixLast]
        _ =
          chosen_cover_object O hO S
            (γ (tPrefix (Fin.last (m + 1).succ))) := by
              simpa using
                congrArg
                  (fun z : I ↦ chosen_cover_object O hO S (γ z))
                  hlast_eq
    have hprefixTail :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points
              (shared_tuple_prefix_points w kPoint)
              kPrev)
            (u := shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              kPrev)
            (shared_tuple_prefix_subordinate
              γ
              (shared_tuple_prefix_points w kPoint)
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              hcanonical_sub
              kPrev) ≫
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_suffix_points
              (shared_tuple_prefix_points w kPoint)
              kPrev)
            (u := shared_tuple_suffix_labels
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              kPrev)
            (shared_tuple_suffix_subordinate
              γ
              (shared_tuple_prefix_points w kPoint)
              (shared_tuple_cutpoint_labels
                uPrefix
                (by simp)
                sigmaTrunc
                hsigma0Trunc
                hsigma1Trunc
                hsigmamonoTrunc)
              hcanonical_sub
              kPrev) ≍
          subdivision_morphism O hO hinter S γ
              (t := tTrunc)
              (u := uTrunc)
              (fun q : Fin m.succ ↦ huPrefix q.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (tTrunc (Fin.last m.succ))
              (tPrefix (Fin.last (m + 1).succ))
              (uPrefix (Fin.last (m + 1)))
              (huPrefix (Fin.last (m + 1))) := by
      -- Compose the predecessor collapse with the terminal shared-block collapse.
      exact
        CategoryTheory.heq_comp
          hsource
          hmid
          htarget
          (hprefixLabelsHeq.trans hprevCollapse)
          (htailCollapse.trans htailTransport)
    have hfull_explicit :
        subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            huPrefix =
          subdivision_morphism O hO hinter S γ
              (t := tTrunc)
              (u := uTrunc)
              (fun q : Fin m.succ ↦ huPrefix q.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (tTrunc (Fin.last m.succ))
              (tPrefix (Fin.last (m + 1).succ))
              (uPrefix (Fin.last (m + 1)))
              (huPrefix (Fin.last (m + 1))) := by
      -- One recursive unfold of the explicit prefix subdivision isolates its final interval.
      rfl
    exact hreassembly.trans (hprefixTail.trans hfull_explicit.heq.symm)

/-- The literal shared prefix ambient tuple equipped with its
transported canonical cutpoint labels collapses to the transported explicit prefix
subdivision. -/
private theorem shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit_core
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (kPoint : Fin (N + 1))
    (tPrefix : Fin (m.succ + 1) → I)
    (uPrefix : Fin m.succ → TopologicalSpace.IsOpenCover.Index O)
    (huPrefix :
      ∀ q : Fin m.succ, Set.range (γ.subpath (tPrefix q.castSucc) (tPrefix q.succ)) ⊆ O (uPrefix q))
    (sigmaTrunc : Fin (m.succ + 1) → Fin (kPoint.1 + 1))
    (hsigma0Trunc : sigmaTrunc 0 = 0)
    (hsigma1Trunc : sigmaTrunc (Fin.last m.succ) = Fin.last kPoint.1)
    (hsigmamonoTrunc : Monotone sigmaTrunc)
    (hsigmaeqTrunc :
      ∀ j : Fin (m.succ + 1),
        shared_tuple_prefix_points w kPoint (sigmaTrunc j) = tPrefix j)
    (hcanonical_sub :
      ∀ q : Fin kPoint.1,
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points w kPoint q.castSucc)
              (shared_tuple_prefix_points w kPoint q.succ)) ⊆
          O (shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc
            q)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w kPoint)
        (u := shared_tuple_cutpoint_labels
          uPrefix
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc)
        hcanonical_sub ≍
    subdivision_morphism O hO hinter S γ
        (t := tPrefix)
        (u := uPrefix)
        huPrefix := by
  induction m generalizing N w hwmono kPoint with
  | zero =>
      -- Collapse the transported shared prefix to the unique explicit interval.
      exact
        shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit_core_base
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := w)
          (hwmono := hwmono)
          (kPoint := kPoint)
          (tPrefix := tPrefix)
          (uPrefix := uPrefix)
          (huPrefix := huPrefix)
          (sigmaTrunc := sigmaTrunc)
          (hsigma0Trunc := hsigma0Trunc)
          (hsigma1Trunc := hsigma1Trunc)
          (hsigmamonoTrunc := hsigmamonoTrunc)
          (hsigmaeqTrunc := hsigmaeqTrunc)
          (hcanonical_sub := hcanonical_sub)
  | succ m ih =>
      let kPrev : Fin (kPoint.1 + 1) := sigmaTrunc (Fin.castSucc (Fin.last (m + 1)))
      let tTrunc : Fin (m.succ + 1) → I := fun q ↦ tPrefix q.castSucc
      let uTrunc : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ uPrefix q.castSucc
      obtain ⟨sigmaPrev, hsigma0Prev, hsigma1Prev, hsigmamonoPrev, hsigmaeqPrev, hlabelsPrev⟩ :=
        shared_tuple_prefix_transport_to_previous_cutpoint
          (w := w)
          (kPoint := kPoint)
          (tPrefix := tPrefix)
          (uPrefix := uPrefix)
          (sigmaTrunc := sigmaTrunc)
          (hsigma0Trunc := hsigma0Trunc)
          (hsigma1Trunc := hsigma1Trunc)
          (hsigmamonoTrunc := hsigmamonoTrunc)
          (hsigmaeqTrunc := hsigmaeqTrunc)
      have hcanonical_sub_prev :
          ∀ q : Fin kPrev.1,
            Set.range
                (γ.subpath
                  (shared_tuple_prefix_points
                    (shared_tuple_prefix_points w kPoint)
                    kPrev
                    q.castSucc)
                  (shared_tuple_prefix_points
                    (shared_tuple_prefix_points w kPoint)
                    kPrev
                    q.succ)) ⊆
              O (shared_tuple_cutpoint_labels
                uTrunc
                (by simp)
                sigmaPrev
                hsigma0Prev
                hsigma1Prev
                hsigmamonoPrev
                q) := by
        -- The transported predecessor tuple inherits the canonical cutpoint-block subordinacy data
        -- from the ambient prefix.
        exact
          shared_tuple_prefix_transport_cutpoint_block_subordinate
            (γ := γ)
            (w := shared_tuple_prefix_points w kPoint)
            (hwmono := shared_tuple_prefix_points_monotone w hwmono kPoint)
            (t := tPrefix)
            (u := uPrefix)
            (hu := huPrefix)
            (kPoint := kPrev)
            (sigmaTrunc := sigmaPrev)
            (hsigma0Trunc := hsigma0Prev)
            (hsigma1Trunc := hsigma1Prev)
            (hsigmamonoTrunc := hsigmamonoPrev)
            (hsigmaeqTrunc := hsigmaeqPrev)
      have hprevCollapse :
          subdivision_morphism O hO hinter S γ
              (t := shared_tuple_prefix_points
                (shared_tuple_prefix_points w kPoint)
                kPrev)
              (u := shared_tuple_cutpoint_labels
                uTrunc
                (by simp)
                sigmaPrev
                hsigma0Prev
                hsigma1Prev
                hsigmamonoPrev)
              hcanonical_sub_prev ≍
            subdivision_morphism O hO hinter S γ
              (t := tTrunc)
              (u := uTrunc)
              (fun q : Fin m.succ ↦ huPrefix q.castSucc) := by
        -- Apply the induction hypothesis to the transported predecessor prefix tuple.
        exact
          ih
            (w := shared_tuple_prefix_points w kPoint)
            (hwmono := shared_tuple_prefix_points_monotone w hwmono kPoint)
            (kPoint := kPrev)
            (tPrefix := tTrunc)
            (uPrefix := uTrunc)
            (huPrefix := fun q : Fin m.succ ↦ huPrefix q.castSucc)
            (sigmaTrunc := sigmaPrev)
            (hsigma0Trunc := hsigma0Prev)
            (hsigma1Trunc := hsigma1Prev)
            (hsigmamonoTrunc := hsigmamonoPrev)
            (hsigmaeqTrunc := hsigmaeqPrev)
            (hcanonical_sub := hcanonical_sub_prev)
      exact
        shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit_core_succ_step
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := w)
          (hwmono := hwmono)
          (kPoint := kPoint)
          (tPrefix := tPrefix)
          (uPrefix := uPrefix)
          (huPrefix := huPrefix)
          (sigmaTrunc := sigmaTrunc)
          (hsigma0Trunc := hsigma0Trunc)
          (hsigma1Trunc := hsigma1Trunc)
          (hsigmamonoTrunc := hsigmamonoTrunc)
          (hsigmaeqTrunc := hsigmaeqTrunc)
          (hcanonical_sub := hcanonical_sub)
          (sigmaPrev := sigmaPrev)
          (hsigma0Prev := hsigma0Prev)
          (hsigma1Prev := hsigma1Prev)
          (hsigmamonoPrev := hsigmamonoPrev)
          (hsigmaeqPrev := hsigmaeqPrev)
          (hlabelsPrev := hlabelsPrev)
          (hcanonical_sub_prev := hcanonical_sub_prev)
          (hprevCollapse := hprevCollapse)

/-- In the strict successor branch, the ambient shared-tuple composite
factors heterogeneously as the literal shared prefix up to the previous explicit cutpoint followed
by the literal terminal suffix starting at that cutpoint. -/
private theorem shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (t : Fin ((m + 1).succ + 1) → I)
    (hn : (m + 1).succ ≠ 0)
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (m + 1).succ, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (sigma : Fin ((m + 1).succ + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last (m + 1).succ) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin ((m + 1).succ + 1), w (sigma j) = t j) :
    let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
    let tPrefix : Fin (m.succ + 1) → I := fun q ↦ t q.castSucc
    let uPrefix : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ u q.castSucc
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w kPoint)
        (u := shared_tuple_prefix_labels
          (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          kPoint)
        (shared_tuple_prefix_subordinate
          γ
          w
          (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          (shared_tuple_cutpoint_block_subordinate
            (γ := γ)
            (t := t)
            (w := w)
            (hn := hn)
            (sigma := sigma)
            (hsigma0 := hsigma0)
            (hsigma1 := hsigma1)
            (hsigmamono := hsigmamono)
            (hsigmaeq := hsigmaeq)
            (hwmono := hwmono)
            (u := u)
            (hu := hu))
          kPoint) ≍
      subdivision_morphism O hO hinter S γ
        (t := tPrefix)
        (u := uPrefix)
        (fun q : Fin m.succ ↦ hu q.castSucc) := by
  dsimp
  obtain ⟨sigmaTrunc, hsigma0Trunc, hsigma1Trunc, hsigmamonoTrunc, hsigmaeqTrunc, hlabels⟩ :=
    subdivision_morphism_prefix_transport_to_sigma_truncation
      (t := t)
      (w := w)
      (hn := hn)
      (u := u)
      (sigma := sigma)
      (hsigma0 := hsigma0)
      (hsigma1 := hsigma1)
      (hsigmamono := hsigmamono)
      (hsigmaeq := hsigmaeq)
  have hcanonical_sub :
      ∀ q : Fin (sigma (Fin.castSucc (Fin.last (m + 1)))).1,
        Set.range
            (γ.subpath
              (shared_tuple_prefix_points w (sigma (Fin.castSucc (Fin.last (m + 1)))) q.castSucc)
              (shared_tuple_prefix_points w (sigma (Fin.castSucc (Fin.last (m + 1)))) q.succ)) ⊆
          O (shared_tuple_cutpoint_labels
            (fun r : Fin m.succ ↦ u r.castSucc)
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc
            q) := by
    -- The transported breakpoint data already supply the canonical cutpoint-block labels on the
    -- literal shared prefix ambient tuple.
    exact
      shared_tuple_prefix_transport_cutpoint_block_subordinate
        (γ := γ)
        (w := w)
        (hwmono := hwmono)
        (t := t)
        (u := u)
        (hu := hu)
        (kPoint := sigma (Fin.castSucc (Fin.last (m + 1))))
        (sigmaTrunc := sigmaTrunc)
        (hsigma0Trunc := hsigma0Trunc)
        (hsigma1Trunc := hsigma1Trunc)
        (hsigmamonoTrunc := hsigmamonoTrunc)
        (hsigmaeqTrunc := hsigmaeqTrunc)
  have hrewrite :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points w (sigma (Fin.castSucc (Fin.last (m + 1)))))
          (u := shared_tuple_prefix_labels
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (sigma (Fin.castSucc (Fin.last (m + 1)))))
          (shared_tuple_prefix_subordinate
            γ
            w
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu))
            (sigma (Fin.castSucc (Fin.last (m + 1))))) =
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points w (sigma (Fin.castSucc (Fin.last (m + 1)))))
          (u := shared_tuple_cutpoint_labels
            (fun r : Fin m.succ ↦ u r.castSucc)
            (by simp)
            sigmaTrunc
            hsigma0Trunc
            hsigma1Trunc
            hsigmamonoTrunc)
          hcanonical_sub := by
    -- On the literal shared prefix, the point tuple is fixed, so the only remaining freedom is
    -- which subordinate label family is used on each interval.
    exact
      subdivision_morphism_eq_of_same_points
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := shared_tuple_prefix_points w (sigma (Fin.castSucc (Fin.last (m + 1)))))
        (u := shared_tuple_prefix_labels
          (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          (sigma (Fin.castSucc (Fin.last (m + 1)))))
        (v := shared_tuple_cutpoint_labels
          (fun r : Fin m.succ ↦ u r.castSucc)
          (by simp)
          sigmaTrunc
          hsigma0Trunc
          hsigma1Trunc
          hsigmamonoTrunc)
        (hu := shared_tuple_prefix_subordinate
          γ
          w
          (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          (shared_tuple_cutpoint_block_subordinate
            (γ := γ)
            (t := t)
            (w := w)
            (hn := hn)
            (sigma := sigma)
            (hsigma0 := hsigma0)
            (hsigma1 := hsigma1)
            (hsigmamono := hsigmamono)
            (hsigmaeq := hsigmaeq)
            (hwmono := hwmono)
            (u := u)
            (hu := hu))
          (sigma (Fin.castSucc (Fin.last (m + 1)))))
        (hv := hcanonical_sub)
  rw [hrewrite]
  -- The transported literal prefix comparison is now isolated in the dedicated prefix-core
  -- helper, so this theorem is just the interface-alignment adapter back to the original
  -- shared-prefix statement.
  let _ := hlabels
  exact
    shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit_core
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (hwmono := hwmono)
      (kPoint := sigma (Fin.castSucc (Fin.last (m + 1))))
      (tPrefix := fun q ↦ t q.castSucc)
      (uPrefix := fun q ↦ u q.castSucc)
      (huPrefix := fun q : Fin m.succ ↦ hu q.castSucc)
      (sigmaTrunc := sigmaTrunc)
      (hsigma0Trunc := hsigma0Trunc)
      (hsigma1Trunc := hsigma1Trunc)
      (hsigmamonoTrunc := hsigmamonoTrunc)
      (hsigmaeqTrunc := hsigmaeqTrunc)
      (hcanonical_sub := hcanonical_sub)

/-- In the strict successor branch, the ambient shared-tuple composite
factors heterogeneously as the literal shared prefix up to the previous explicit cutpoint followed
by the literal terminal suffix starting at that cutpoint. -/
private theorem shared_tuple_cutpoint_reassembly_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (t : Fin ((m + 1).succ + 1) → I)
    (hn : (m + 1).succ ≠ 0)
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (m + 1).succ, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (sigma : Fin ((m + 1).succ + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last (m + 1).succ) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin ((m + 1).succ + 1), w (sigma j) = t j)
    (hwmono : Monotone w)
    (hk : sigma (Fin.castSucc (Fin.last (m + 1))) ≠ Fin.last N) :
    let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
    subdivision_morphism O hO hinter S γ
        (t := w)
        (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
        (shared_tuple_cutpoint_block_subordinate
          (γ := γ)
          (t := t)
          (w := w)
          (hn := hn)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
          (hwmono := hwmono)
          (u := u)
          (hu := hu)) ≍
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points w kPoint)
          (u := shared_tuple_prefix_labels
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            kPoint)
          (shared_tuple_prefix_subordinate
            γ
            w
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu))
            kPoint) ≫
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w kPoint)
          (u := shared_tuple_suffix_labels
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            kPoint)
          (shared_tuple_suffix_subordinate
            γ
            w
            (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu))
            kPoint) := by
  -- This is now a direct specialization of the ambient literal cutpoint reassembly theorem to the
  -- shared tuple relabelled by its canonical cutpoint blocks.
  dsimp
  exact
    subdivision_morphism_literal_nonterminal_cutpoint_reassembly_heq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
      (hv := shared_tuple_cutpoint_block_subordinate
        (γ := γ)
        (t := t)
        (w := w)
        (hn := hn)
        (sigma := sigma)
        (hsigma0 := hsigma0)
        (hsigma1 := hsigma1)
        (hsigmamono := hsigmamono)
        (hsigmaeq := hsigmaeq)
        (hwmono := hwmono)
        (u := u)
        (hu := hu))
      (kPoint := sigma (Fin.castSucc (Fin.last (m + 1))))
      hk

/-- Once the shared tuple is relabelled by canonical cutpoint blocks, its
subdivision composite collapses block-by-block back to the original explicit subdivision. -/
private theorem subdivision_morphism_eq_of_cutpoint_blocks_succ_step
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N m : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (t : Fin ((m + 1).succ + 1) → I)
    (hn : (m + 1).succ ≠ 0)
    (u : Fin (m + 1).succ → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin (m + 1).succ, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (sigma : Fin ((m + 1).succ + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last (m + 1).succ) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin ((m + 1).succ + 1), w (sigma j) = t j)
    (ih :
      ∀ (t : Fin (m.succ + 1) → I) (hn : m.succ ≠ 0)
        (u : Fin m.succ → TopologicalSpace.IsOpenCover.Index O)
        (hu : ∀ k : Fin m.succ, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
        (sigma : Fin (m.succ + 1) → Fin (N + 1))
        (hsigma0 : sigma 0 = 0)
        (hsigma1 : sigma (Fin.last m.succ) = Fin.last N)
        (hsigmamono : Monotone sigma)
        (hsigmaeq : ∀ j : Fin (m.succ + 1), w (sigma j) = t j),
          subdivision_morphism O hO hinter S γ
              (t := w)
              (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              (shared_tuple_cutpoint_block_subordinate
                (γ := γ)
                (t := t)
                (w := w)
                (hn := hn)
                (sigma := sigma)
                (hsigma0 := hsigma0)
                (hsigma1 := hsigma1)
                (hsigmamono := hsigmamono)
                (hsigmaeq := hsigmaeq)
                (hwmono := hwmono)
                (u := u)
                (hu := hu)) ≍
            subdivision_morphism O hO hinter S γ
              (t := t)
              (u := u)
              hu) :
    subdivision_morphism O hO hinter S γ
        (t := w)
        (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
        (shared_tuple_cutpoint_block_subordinate
          (γ := γ)
          (t := t)
          (w := w)
          (hn := hn)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
          (hwmono := hwmono)
          (u := u)
          (hu := hu)) ≍
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  let tPrefix : Fin (m.succ + 1) → I := fun q ↦ t q.castSucc
  let uPrefix : Fin m.succ → TopologicalSpace.IsOpenCover.Index O := fun q ↦ u q.castSucc
  let sigmaPrefix : Fin (m.succ + 1) → Fin (N + 1) := fun q ↦ sigma q.castSucc
  have hsigma0Prefix : sigmaPrefix 0 = 0 := by
    -- The truncated explicit prefix still starts at the first shared breakpoint.
    simpa [sigmaPrefix] using hsigma0
  have hsigmamonoPrefix : Monotone sigmaPrefix := by
    -- Monotonicity survives after deleting the final explicit breakpoint.
    intro a b hab
    exact hsigmamono (show a.castSucc ≤ b.castSucc by simpa using hab)
  by_cases hk : sigma (Fin.castSucc (Fin.last (m + 1))) = Fin.last N
  · have hsigma1Prefix : sigmaPrefix (Fin.last m.succ) = Fin.last N := by
      -- In the degenerate-terminal case, the truncated explicit prefix already reaches the final
      -- shared breakpoint.
      simpa [sigmaPrefix] using hk
    have hsigmaeqPrefix : ∀ j : Fin (m.succ + 1), w (sigmaPrefix j) = tPrefix j := by
      -- The truncated comparison data are inherited from the original breakpoint comparison.
      intro j
      simpa [sigmaPrefix, tPrefix] using hsigmaeq j.castSucc
    have hlabels :
        shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono =
          shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaPrefix
            hsigma0Prefix
            hsigma1Prefix
            hsigmamonoPrefix := by
      funext k
      let j :=
        shared_tuple_cutpoint_block
          (by simp)
          sigmaPrefix
          hsigma0Prefix
          hsigma1Prefix
          hsigmamonoPrefix
          k
      have hj :
          sigmaPrefix j.castSucc ≤ k.castSucc ∧
            k.succ ≤ sigmaPrefix j.succ := by
        -- The prefix cutpoint block already records the same consecutive shared-interval bounds.
        simpa [j] using
          shared_tuple_cutpoint_block_spec
            (by simp)
            sigmaPrefix
            hsigma0Prefix
            hsigma1Prefix
            hsigmamonoPrefix
            k
      have horig :
          shared_tuple_cutpoint_block hn sigma hsigma0 hsigma1 hsigmamono k = j.castSucc := by
        -- Those same bounds identify the original cutpoint block as the cast-successor of the
        -- truncated one.
        apply
          shared_tuple_cutpoint_block_eq_of_between
            (hn := hn)
            (sigma := sigma)
            (hsigma0 := hsigma0)
            (hsigma1 := hsigma1)
            (hsigmamono := hsigmamono)
        · simpa [sigmaPrefix, j] using hj.1
        · simpa [sigmaPrefix, j] using hj.2
      -- After rewriting the canonical cutpoint block, both label families are literally the same.
      simp [shared_tuple_cutpoint_labels, uPrefix, sigmaPrefix, j, horig]
    have hshared :
        subdivision_morphism O hO hinter S γ
            (t := w)
            (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu)) ≍
          subdivision_morphism O hO hinter S γ
            (t := w)
            (u := shared_tuple_cutpoint_labels
              uPrefix
              (by simp)
              sigmaPrefix
              hsigma0Prefix
              hsigma1Prefix
              hsigmamonoPrefix)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := tPrefix)
              (w := w)
              (hn := by simp)
              (sigma := sigmaPrefix)
              (hsigma0 := hsigma0Prefix)
              (hsigma1 := hsigma1Prefix)
              (hsigmamono := hsigmamonoPrefix)
              (hsigmaeq := hsigmaeqPrefix)
              (hwmono := hwmono)
              (u := uPrefix)
              (hu := fun k : Fin m.succ ↦ hu k.castSucc)) := by
      -- The shared tuple keeps the same breakpoints; only the now-superfluous terminal explicit
      -- label is removed.
      exact
        subdivision_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (t := w)
          (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
          (u' := shared_tuple_cutpoint_labels
            uPrefix
            (by simp)
            sigmaPrefix
            hsigma0Prefix
            hsigma1Prefix
            hsigmamonoPrefix)
          (ht := rfl)
          (hu := hlabels)
    have hprefix :
        subdivision_morphism O hO hinter S γ
            (t := w)
            (u := shared_tuple_cutpoint_labels
              uPrefix
              (by simp)
              sigmaPrefix
              hsigma0Prefix
              hsigma1Prefix
              hsigmamonoPrefix)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := tPrefix)
              (w := w)
              (hn := by simp)
              (sigma := sigmaPrefix)
              (hsigma0 := hsigma0Prefix)
              (hsigma1 := hsigma1Prefix)
              (hsigmamono := hsigmamonoPrefix)
              (hsigmaeq := hsigmaeqPrefix)
              (hwmono := hwmono)
              (u := uPrefix)
              (hu := fun k : Fin m.succ ↦ hu k.castSucc)) ≍
          subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            (fun k : Fin m.succ ↦ hu k.castSucc) := by
      -- Once the degenerate terminal interval is deleted, the induction hypothesis applies to the
      -- truncated explicit subdivision.
      exact
        ih
          tPrefix
          (by simp)
          uPrefix
          (fun k : Fin m.succ ↦ hu k.castSucc)
          sigmaPrefix
          hsigma0Prefix
          hsigma1Prefix
          hsigmamonoPrefix
          hsigmaeqPrefix
    have hsigma_same :
        sigma (Fin.castSucc (Fin.last (m + 1))) =
          sigma ((Fin.last (m + 1)).succ) := by
      -- The degenerate terminal explicit interval has both endpoints at the final shared
      -- breakpoint.
      calc
        sigma (Fin.castSucc (Fin.last (m + 1))) = Fin.last N := hk
        _ = sigma ((Fin.last (m + 1)).succ) := by simpa using hsigma1.symm
    have hdeg :
        t (Fin.castSucc (Fin.last (m + 1))) =
          t ((Fin.last (m + 1)).succ) := by
      -- Therefore the terminal explicit interval is itself degenerate.
      exact
        explicit_interval_eq_of_sigma_eq
          t
          w
          sigma
          hsigmaeq
          (Fin.last (m + 1))
          hsigma_same
    have hconst_sub :
        Set.range
            (γ.subpath
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t (Fin.castSucc (Fin.last (m + 1))))) ⊆
          O (u (Fin.last (m + 1))) := by
      -- Rewriting the degenerate subpath by `hdeg` turns it into the original final explicit
      -- interval, whose cover containment is already `hu`.
      intro z hz
      have hz' :
          z ∈ Set.range
            (γ.subpath
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t ((Fin.last (m + 1)).succ))) := by
        rcases hz with ⟨s, rfl⟩
        refine ⟨s, ?_⟩
        rw [hdeg]
      exact hu (Fin.last (m + 1)) hz'
    have hlast_heq :
        local_subpath_morphism O hO hinter S γ
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t ((Fin.last (m + 1)).succ))
            (u (Fin.last (m + 1)))
            (hu (Fin.last (m + 1))) ≍
          local_subpath_morphism O hO hinter S γ
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t (Fin.castSucc (Fin.last (m + 1))))
            (u (Fin.last (m + 1)))
            hconst_sub := by
      -- Replacing the terminal target by the equal source isolates the constant-path case.
      exact
        local_subpath_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := t (Fin.castSucc (Fin.last (m + 1))))
          (a' := t (Fin.castSucc (Fin.last (m + 1))))
          (b := t ((Fin.last (m + 1)).succ))
          (b' := t (Fin.castSucc (Fin.last (m + 1))))
          (i := u (Fin.last (m + 1)))
          (i' := u (Fin.last (m + 1)))
          rfl
          hdeg.symm
          rfl
          (hsub := hu (Fin.last (m + 1)))
          (hsub' := hconst_sub)
    have hlast_id :
        local_subpath_morphism O hO hinter S γ
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t (Fin.castSucc (Fin.last (m + 1))))
            (u (Fin.last (m + 1)))
            hconst_sub =
          𝟙 (chosen_cover_object O hO S
            (γ (t (Fin.castSucc (Fin.last (m + 1)))))) := by
      -- A degenerate local segment contributes the identity.
      exact
        local_subpath_morphism_eq_id_of_eq_endpoints
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := t (Fin.castSucc (Fin.last (m + 1))))
          (i := u (Fin.last (m + 1)))
          (hsub := hconst_sub)
    have hobj_last :
        chosen_cover_object O hO S (γ (t (Fin.castSucc (Fin.last (m + 1))))) =
          chosen_cover_object O hO S (γ (t ((Fin.last (m + 1)).succ))) := by
      -- The chosen endpoint objects agree because the terminal explicit interval is degenerate.
      exact congrArg (chosen_cover_object O hO S) (congrArg γ hdeg)
    have htail_heq :
        local_subpath_morphism O hO hinter S γ
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t ((Fin.last (m + 1)).succ))
            (u (Fin.last (m + 1)))
            (hu (Fin.last (m + 1))) ≍
          𝟙 (chosen_cover_object O hO S
            (γ (t (Fin.castSucc (Fin.last (m + 1)))))) := by
      -- Keep the terminal factor as a heterogeneous identity so the endpoint transport remains
      -- explicit in the final composition.
      exact hlast_heq.trans hlast_id.heq
    have hcomp_heq :
        subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            (fun k : Fin m.succ ↦ hu k.castSucc) ≫
          local_subpath_morphism O hO hinter S γ
            (t (Fin.castSucc (Fin.last (m + 1))))
            (t ((Fin.last (m + 1)).succ))
            (u (Fin.last (m + 1)))
            (hu (Fin.last (m + 1))) ≍
          subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            (fun k : Fin m.succ ↦ hu k.castSucc) := by
      have hcomp_to_id :
          subdivision_morphism O hO hinter S γ
              (t := tPrefix)
              (u := uPrefix)
              (fun k : Fin m.succ ↦ hu k.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t ((Fin.last (m + 1)).succ))
              (u (Fin.last (m + 1)))
              (hu (Fin.last (m + 1))) ≍
          subdivision_morphism O hO hinter S γ
              (t := tPrefix)
              (u := uPrefix)
              (fun k : Fin m.succ ↦ hu k.castSucc) ≫
            𝟙 (chosen_cover_object O hO S
              (γ (t (Fin.castSucc (Fin.last (m + 1)))))) := by
        -- Compose the unchanged prefix with the heterogeneous identity description of the terminal
        -- factor.
        exact CategoryTheory.heq_comp rfl rfl hobj_last.symm HEq.rfl htail_heq
      -- After replacing the terminal factor by the identity, the explicit prefix composite is
      -- unchanged.
      exact hcomp_to_id.trans
        (CategoryTheory.Category.comp_id
          (subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            (fun k : Fin m.succ ↦ hu k.castSucc))).heq
    have hfull_explicit :
        subdivision_morphism O hO hinter S γ
            (t := t)
            (u := u)
            hu ≍
          subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            (fun k : Fin m.succ ↦ hu k.castSucc) := by
      -- Unfold the explicit subdivision once and then use the heterogeneous `comp_id`
      -- normalization above.
      exact (rfl : subdivision_morphism O hO hinter S γ (t := t) (u := u) hu =
          subdivision_morphism O hO hinter S γ
              (t := tPrefix)
              (u := uPrefix)
              (fun k : Fin m.succ ↦ hu k.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (t (Fin.castSucc (Fin.last (m + 1))))
              (t ((Fin.last (m + 1)).succ))
              (u (Fin.last (m + 1)))
              (hu (Fin.last (m + 1)))).heq.trans hcomp_heq
    exact hshared.trans (hprefix.trans hfull_explicit.symm)
  · -- The only remaining case is the genuine terminal sigma-block reassembly where the previous
    -- explicit cutpoint lands strictly before the final shared breakpoint.
    let kPoint : Fin (N + 1) := sigma (Fin.castSucc (Fin.last (m + 1)))
    have hreassembly :
        subdivision_morphism O hO hinter S γ
            (t := w)
            (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
            (shared_tuple_cutpoint_block_subordinate
              (γ := γ)
              (t := t)
              (w := w)
              (hn := hn)
              (sigma := sigma)
              (hsigma0 := hsigma0)
              (hsigma1 := hsigma1)
              (hsigmamono := hsigmamono)
              (hsigmaeq := hsigmaeq)
              (hwmono := hwmono)
              (u := u)
              (hu := hu)) ≍
          subdivision_morphism O hO hinter S γ
              (t := shared_tuple_prefix_points w kPoint)
              (u := shared_tuple_prefix_labels
                (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
                kPoint)
              (shared_tuple_prefix_subordinate
                γ
                w
                (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
                (shared_tuple_cutpoint_block_subordinate
                  (γ := γ)
                  (t := t)
                  (w := w)
                  (hn := hn)
                  (sigma := sigma)
                  (hsigma0 := hsigma0)
                  (hsigma1 := hsigma1)
                  (hsigmamono := hsigmamono)
                  (hsigmaeq := hsigmaeq)
                  (hwmono := hwmono)
                  (u := u)
                  (hu := hu))
                kPoint) ≫
            subdivision_morphism O hO hinter S γ
              (t := shared_tuple_suffix_points w kPoint)
              (u := shared_tuple_suffix_labels
                (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
                kPoint)
              (shared_tuple_suffix_subordinate
                γ
                w
                (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
                (shared_tuple_cutpoint_block_subordinate
                  (γ := γ)
                  (t := t)
                  (w := w)
                  (hn := hn)
                  (sigma := sigma)
                  (hsigma0 := hsigma0)
                  (hsigma1 := hsigma1)
                  (hsigmamono := hsigmamono)
                  (hsigmaeq := hsigmaeq)
                  (hwmono := hwmono)
                  (u := u)
                  (hu := hu))
                kPoint) := by
      -- The ambient shared tuple now factors at the strict cutpoint into the literal prefix and
      -- the literal terminal suffix.
      exact
        shared_tuple_cutpoint_reassembly_heq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := w)
          (t := t)
          (hn := hn)
          (u := u)
          (hu := hu)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
          (hwmono := hwmono)
          hk
    have hkPoint_eq :
        w kPoint =
          tPrefix (Fin.last m.succ) := by
      -- The previous explicit cutpoint and the last breakpoint of the truncated explicit prefix
      -- are the same shared tuple point.
      simpa [kPoint, tPrefix] using hsigmaeq (Fin.castSucc (Fin.last (m + 1)))
    have hlast_eq :
        w (Fin.last N) =
          t (Fin.last (m + 1).succ) := by
      -- The terminal explicit breakpoint is the final shared breakpoint.
      calc
        w (Fin.last N) = w (sigma (Fin.last (m + 1).succ)) := by rw [← hsigma1]
        _ = t (Fin.last (m + 1).succ) := hsigmaeq (Fin.last (m + 1).succ)
    have hprefix :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w kPoint)
            (u := shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              kPoint)
            (shared_tuple_prefix_subordinate
              γ
              w
              (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              (shared_tuple_cutpoint_block_subordinate
                (γ := γ)
                (t := t)
                (w := w)
                (hn := hn)
                (sigma := sigma)
                (hsigma0 := hsigma0)
                (hsigma1 := hsigma1)
                (hsigmamono := hsigmamono)
                (hsigmaeq := hsigmaeq)
                (hwmono := hwmono)
                (u := u)
                (hu := hu))
              kPoint) ≍
          subdivision_morphism O hO hinter S γ
            (t := tPrefix)
            (u := uPrefix)
            (fun q : Fin m.succ ↦ hu q.castSucc) := by
      -- The new prefix-model helper replaces the ambient shared tuple by the literal shared prefix
      -- ending at the previous explicit cutpoint.
      exact
        shared_tuple_prefix_cutpoint_blocks_eq_truncated_explicit
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := w)
          (hwmono := hwmono)
          (t := t)
          (hn := hn)
          (u := u)
          (hu := hu)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
    obtain ⟨hterminal_sub, htailCollapse⟩ :=
      shared_tuple_cutpoint_terminal_suffix_collapse
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (w := w)
        (hwmono := hwmono)
        (t := t)
        (hn := hn)
        (u := u)
        (hu := hu)
        (sigma := sigma)
        (hsigma0 := hsigma0)
        (hsigma1 := hsigma1)
        (hsigmamono := hsigmamono)
        (hsigmaeq := hsigmaeq)
        hk
    have htailTransport :
        local_subpath_morphism O hO hinter S γ
            (w kPoint)
            (w (Fin.last N))
            (u (Fin.last (m + 1)))
            hterminal_sub ≍
          local_subpath_morphism O hO hinter S γ
            (tPrefix (Fin.last m.succ))
            (t (Fin.last (m + 1).succ))
            (u (Fin.last (m + 1)))
            (hu (Fin.last (m + 1))) := by
      -- Normalize the terminal suffix endpoints back to the final explicit interval.
      exact
        local_subpath_morphism_heq_of_eq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (a := w kPoint)
          (a' := tPrefix (Fin.last m.succ))
          (b := w (Fin.last N))
          (b' := t (Fin.last (m + 1).succ))
          (i := u (Fin.last (m + 1)))
          (i' := u (Fin.last (m + 1)))
          hkPoint_eq
          hlast_eq
          rfl
          (hsub := hterminal_sub)
          (hsub' := hu (Fin.last (m + 1)))
    have hsource :
        chosen_cover_object O hO S
            (γ (shared_tuple_prefix_points w kPoint 0)) =
          chosen_cover_object O hO S (γ (tPrefix 0)) := by
      -- Both source objects are the chosen object of the initial path point.
      simpa [shared_tuple_prefix_points, tPrefix, hsigma0] using
        congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) (hsigmaeq 0)
    have hmid :
        chosen_cover_object O hO S
            (γ
              (shared_tuple_prefix_points w kPoint
                (Fin.last kPoint.1))) =
          chosen_cover_object O hO S
            (γ (tPrefix (Fin.last m.succ))) := by
      -- The target of the literal shared prefix is the explicit breakpoint at the cutpoint.
      simpa [shared_tuple_prefix_points] using
        congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) hkPoint_eq
    have htarget :
        chosen_cover_object O hO S
            (γ
              (shared_tuple_suffix_points w kPoint
                (Fin.last (N - kPoint.1)))) =
          chosen_cover_object O hO S
            (γ (t (Fin.last (m + 1).succ))) := by
      -- The suffix target is the global terminal breakpoint, hence the terminal explicit point.
      have hsuffixLast :
          shared_tuple_suffix_points w kPoint
              (Fin.last (N - kPoint.1)) =
            w (Fin.last N) := by
        -- This is the same endpoint identification used in the terminal-suffix collapse.
        have hlastIndex :
            (⟨kPoint.1 + (Fin.last (N - kPoint.1)).1, by
              have hq : (Fin.last (N - kPoint.1)).1 < N - kPoint.1 + 1 :=
                (Fin.last (N - kPoint.1)).is_lt
              omega⟩ : Fin (N + 1)) =
              Fin.last N := by
          ext
          simp
          omega
        simpa [shared_tuple_suffix_points] using congrArg w hlastIndex
      calc
        chosen_cover_object O hO S
            (γ
              (shared_tuple_suffix_points w kPoint
                (Fin.last (N - kPoint.1)))) =
          chosen_cover_object O hO S (γ (w (Fin.last N))) := by
            rw [hsuffixLast]
        _ = chosen_cover_object O hO S
              (γ (t (Fin.last (m + 1).succ))) := by
            simpa using congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) hlast_eq
    have hprefixTail :
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w kPoint)
            (u := shared_tuple_prefix_labels
              (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              kPoint)
            (shared_tuple_prefix_subordinate
              γ
              w
              (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              (shared_tuple_cutpoint_block_subordinate
                (γ := γ)
                (t := t)
                (w := w)
                (hn := hn)
                (sigma := sigma)
                (hsigma0 := hsigma0)
                (hsigma1 := hsigma1)
                (hsigmamono := hsigmamono)
                (hsigmaeq := hsigmaeq)
                (hwmono := hwmono)
                (u := u)
                (hu := hu))
              kPoint) ≫
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_suffix_points w kPoint)
            (u := shared_tuple_suffix_labels
              (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              kPoint)
            (shared_tuple_suffix_subordinate
              γ
              w
              (shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
              (shared_tuple_cutpoint_block_subordinate
                (γ := γ)
                (t := t)
                (w := w)
                (hn := hn)
                (sigma := sigma)
                (hsigma0 := hsigma0)
                (hsigma1 := hsigma1)
                (hsigmamono := hsigmamono)
                (hsigmaeq := hsigmaeq)
                (hwmono := hwmono)
                (u := u)
                (hu := hu))
              kPoint) ≍
          subdivision_morphism O hO hinter S γ
              (t := tPrefix)
              (u := uPrefix)
              (fun q : Fin m.succ ↦ hu q.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (tPrefix (Fin.last m.succ))
              (t (Fin.last (m + 1).succ))
              (u (Fin.last (m + 1)))
              (hu (Fin.last (m + 1))) := by
      -- Compose the shared-prefix comparison with the terminal-suffix collapse normalized back to
      -- the final explicit interval.
      exact
        CategoryTheory.heq_comp
          hsource
          hmid
          htarget
          hprefix
          (htailCollapse.trans htailTransport)
    have hfull_explicit :
        subdivision_morphism O hO hinter S γ
            (t := t)
            (u := u)
            hu =
          subdivision_morphism O hO hinter S γ
              (t := tPrefix)
              (u := uPrefix)
              (fun q : Fin m.succ ↦ hu q.castSucc) ≫
            local_subpath_morphism O hO hinter S γ
              (tPrefix (Fin.last m.succ))
              (t (Fin.last (m + 1).succ))
              (u (Fin.last (m + 1)))
              (hu (Fin.last (m + 1))) := by
      -- One recursive unfold of the explicit subdivision splits off the final explicit interval.
      rfl
    exact hreassembly.trans (hprefixTail.trans hfull_explicit.heq.symm)

/-- Once the shared tuple is relabelled by canonical cutpoint blocks, its
subdivision composite collapses block-by-block back to the original explicit subdivision. -/
theorem subdivision_morphism_eq_of_cutpoint_blocks
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n N : ℕ}
    (t : Fin (n + 1) → I)
    (w : Fin (N + 1) → I)
    (hn : n ≠ 0)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (sigma : Fin (n + 1) → Fin (N + 1))
    (hsigma0 : sigma 0 = 0)
    (hsigma1 : sigma (Fin.last n) = Fin.last N)
    (hsigmamono : Monotone sigma)
    (hsigmaeq : ∀ j : Fin (n + 1), w (sigma j) = t j)
    (hwmono : Monotone w) :
    subdivision_morphism O hO hinter S γ
        (t := w)
        (u := shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono)
        (shared_tuple_cutpoint_block_subordinate
          (γ := γ)
          (t := t)
          (w := w)
          (hn := hn)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
          (hwmono := hwmono)
          (u := u)
          (hu := hu)) ≍
    subdivision_morphism O hO hinter S γ
        (t := t)
        (u := u)
        hu := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
  induction m with
  | zero =>
      by_cases hN : N = 0
      · subst hN
        have hstart : w 0 = t 0 := by
          simpa [hsigma0] using hsigmaeq 0
        have hend : w 0 = t (Fin.last 1) := by
          have hsig1 : sigma (Fin.last 1) = 0 := by
            simpa using hsigma1
          calc
            w 0 = w (sigma (Fin.last 1)) := by rw [hsig1]
            _ = t (Fin.last 1) := hsigmaeq (Fin.last 1)
        have hsigma_same :
            sigma (Fin.last 0).castSucc = sigma (Fin.last 0).succ := by
          calc
            sigma (Fin.last 0).castSucc = 0 := by simpa [Fin.last] using hsigma0
            _ = sigma (Fin.last 0).succ := by
              symm
              simpa [Fin.last] using hsigma1
        have hdeg :
            t (Fin.last 0).castSucc = t (Fin.last 0).succ := by
          exact explicit_interval_eq_of_sigma_eq t w sigma hsigmaeq (Fin.last 0) hsigma_same
        have hmem :
            γ (w 0) ∈ O (u (Fin.last 0)) := by
          -- The degenerate explicit interval still lies in its cover member, so its unique point
          -- does as well.
          rw [hstart]
          exact
            subpath_source_mem_of_range_subset γ
              (t (Fin.last 0).castSucc)
              (t (Fin.last 0).succ)
              (hu (Fin.last 0))
        have hsub :
            Set.range (γ.subpath (w 0) (w 0)) ⊆ O (u (Fin.last 0)) := by
          -- The unique explicit interval is already degenerate, so its cover label also contains
          -- the constant shared tuple.
          intro z hz
          rcases hz with ⟨s, rfl⟩
          simpa [Path.subpath_self] using hmem
        have hw :
            subdivision_morphism O hO hinter S γ
                (t := w)
                (u := shared_tuple_cutpoint_labels u (by simp) sigma hsigma0 hsigma1 hsigmamono)
                (shared_tuple_cutpoint_block_subordinate
                  (γ := γ)
                  (t := t)
                  (w := w)
                  (hn := by simp)
                  (sigma := sigma)
                  (hsigma0 := hsigma0)
                  (hsigma1 := hsigma1)
                  (hsigmamono := hsigmamono)
                  (hsigmaeq := hsigmaeq)
                  (hwmono := hwmono)
                  (u := u)
                  (hu := hu)) =
              𝟙 (chosen_cover_object O hO S (γ (w 0))) := by
          -- A shared tuple with no intervals contributes the identity by definition.
          simp [subdivision_morphism]
        have ht :
            subdivision_morphism O hO hinter S γ
                (t := t)
                (u := u)
                hu =
              local_subpath_morphism O hO hinter S γ
                (t (Fin.last 0).castSucc)
                (t (Fin.last 0).succ)
                (u (Fin.last 0))
                (hu (Fin.last 0)) := by
          -- With one explicit interval, the recursive subdivision composite is exactly that single
          -- local segment morphism.
          simp [subdivision_morphism]
        have hlocal :
            local_subpath_morphism O hO hinter S γ
                (t (Fin.last 0).castSucc)
                (t (Fin.last 0).succ)
                (u (Fin.last 0))
                (hu (Fin.last 0)) ≍
              local_subpath_morphism O hO hinter S γ
                (w 0)
                (w 0)
                (u (Fin.last 0))
                hsub := by
          -- The explicit interval and the shared interval both reduce to the same degenerate
          -- endpoint in this case.
          exact
            local_subpath_morphism_heq_of_eq
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (γ := γ)
              (a := t (Fin.last 0).castSucc)
              (a' := w 0)
              (b := t (Fin.last 0).succ)
              (b' := w 0)
              (i := u (Fin.last 0))
              (i' := u (Fin.last 0))
              hstart.symm
              hend.symm
              rfl
              (hsub := hu (Fin.last 0))
              (hsub' := hsub)
        have hlocal_id :
            local_subpath_morphism O hO hinter S γ
                (w 0)
                (w 0)
                (u (Fin.last 0))
                hsub =
              𝟙 (chosen_cover_object O hO S (γ (w 0))) := by
          -- The remaining local segment is a constant path.
          exact
            local_subpath_morphism_eq_id_of_eq_endpoints
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (γ := γ)
              (a := w 0)
              (i := u (Fin.last 0))
              (hsub := hsub)
        exact hw.heq.trans (hlocal_id.heq.symm.trans (hlocal.symm.trans ht.heq.symm))
      ·
        have hstart : w 0 = t 0 := by
          simpa [hsigma0] using hsigmaeq 0
        have hend : w (Fin.last N) = t (Fin.last 1) := by
          have hsig1 : sigma (Fin.last 1) = Fin.last N := by
            simpa using hsigma1
          calc
            w (Fin.last N) = w (sigma (Fin.last 1)) := by rw [hsig1]
            _ = t (Fin.last 1) := hsigmaeq (Fin.last 1)
        have hsub :
            Set.range (γ.subpath (w 0) (w (Fin.last N))) ⊆ O (u (Fin.last 0)) := by
          -- The full shared tuple has the same endpoints as the unique explicit interval.
          intro z hz
          rcases hz with ⟨s, rfl⟩
          exact
            (hu (Fin.last 0)) ⟨s, by
              change γ.subpath (t 0) (t (Fin.last 1)) s =
                γ.subpath (w 0) (w (Fin.last N)) s
              rw [← hstart, ← hend]⟩
        have hwcollapse :
            subdivision_morphism O hO hinter S γ
                (t := w)
                (u := shared_tuple_cutpoint_labels u (by simp) sigma hsigma0 hsigma1 hsigmamono)
                (shared_tuple_cutpoint_block_subordinate
                  (γ := γ)
                  (t := t)
                  (w := w)
                  (hn := by simp)
                  (sigma := sigma)
                  (hsigma0 := hsigma0)
                  (hsigma1 := hsigma1)
                  (hsigmamono := hsigmamono)
                  (hsigmaeq := hsigmaeq)
                  (hwmono := hwmono)
                  (u := u)
                  (hu := hu)) =
              local_subpath_morphism O hO hinter S γ
                (w 0)
                (w (Fin.last N))
                (u (Fin.last 0))
                hsub := by
          -- The whole shared tuple lies in the unique explicit cover element, so the recursive
          -- subdivision composite collapses to one local segment morphism.
          exact
            subdivision_morphism_eq_local_subpath_morphism_of_range_subset
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (γ := γ)
              (t := w)
              (u := shared_tuple_cutpoint_labels u (by simp) sigma hsigma0 hsigma1 hsigmamono)
              (hu := shared_tuple_cutpoint_block_subordinate
                (γ := γ)
                (t := t)
                (w := w)
                (hn := by simp)
                (sigma := sigma)
                (hsigma0 := hsigma0)
                (hsigma1 := hsigma1)
                (hsigmamono := hsigmamono)
                (hsigmaeq := hsigmaeq)
                (hwmono := hwmono)
                (u := u)
                (hu := hu))
              (hmono := hwmono)
              (hn := hN)
              (i := u (Fin.last 0))
              (hsub := hsub)
        have hlocal :
            local_subpath_morphism O hO hinter S γ
                (w 0)
                (w (Fin.last N))
                (u (Fin.last 0))
                hsub ≍
              local_subpath_morphism O hO hinter S γ
                (t (Fin.last 0).castSucc)
                (t (Fin.last 0).succ)
                (u (Fin.last 0))
                (hu (Fin.last 0)) := by
          -- The shared tuple and the explicit tuple have the same global endpoints.
          exact
            local_subpath_morphism_heq_of_eq
              (hO := hO)
              (hinter := hinter)
              (S := S)
              (γ := γ)
              (a := w 0)
              (a' := t (Fin.last 0).castSucc)
              (b := w (Fin.last N))
              (b' := t (Fin.last 0).succ)
              (i := u (Fin.last 0))
              (i' := u (Fin.last 0))
              hstart
              hend
              rfl
              (hsub := hsub)
              (hsub' := hu (Fin.last 0))
        have ht :
            subdivision_morphism O hO hinter S γ
                (t := t)
                (u := u)
                hu =
              local_subpath_morphism O hO hinter S γ
                (t (Fin.last 0).castSucc)
                (t (Fin.last 0).succ)
                (u (Fin.last 0))
                (hu (Fin.last 0)) := by
          -- With one explicit interval, the recursive composite is already the terminal segment.
          simp [subdivision_morphism]
        exact hwcollapse.heq.trans (hlocal.trans ht.heq.symm)
  | succ m ih =>
      exact
        subdivision_morphism_eq_of_cutpoint_blocks_succ_step
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := w)
          (hwmono := hwmono)
          (t := t)
          (hn := hn)
          (u := u)
          (hu := hu)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
          ih

/-- The chosen subdivision of a path can be replaced by any explicit
endpoint-normalized subordinate subdivision of the same path. -/
theorem chosen_subdivision_morphism_eq_explicit_subdivision
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {n : ℕ}
    (t : Fin (n + 1) → I)
    (hn : n ≠ 0)
    (ht0 : t 0 = 0)
    (ht1 : t (Fin.last n) = 1)
    (hmono : Monotone t)
    (u : Fin n → TopologicalSpace.IsOpenCover.Index O)
    (hu : ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k))
    (hx : γ (t 0) = x)
    (hy : γ (t (Fin.last n)) = y) :
    chosen_subdivision_morphism O hO hinter S γ =
      normalized_subdivision_morphism O hO hinter S γ t u hu hx hy := by
  obtain ⟨N, w, vChosen, hvChosen, href_chosen, hwmono, hw0, hw1, hcontains⟩ :=
    chosen_explicit_subdivision_common_refinement
      (hO := hO)
      (γ := γ)
      (t := t)
      (hn := hn)
      (ht0 := ht0)
      (ht1 := ht1)
      (hmono := hmono)
      (u := u)
      (hu := hu)
  have hchosen_raw :
      chosen_subdivision_morphism O hO hinter S γ ≍
        subdivision_morphism O hO hinter S γ
          (t := chosen_subdivision_points O hO γ)
          (u := chosen_subdivision_labels O hO γ)
          (chosen_subdivision_subordinate O hO γ) := by
    -- Remove the outer endpoint transports from the chosen representative before comparing
    -- subdivision composites on a common tuple.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (chosen_subdivision_morphism O hO hinter S γ)
        (subdivision_morphism O hO hinter S γ
          (t := chosen_subdivision_points O hO γ)
          (u := chosen_subdivision_labels O hO γ)
          (chosen_subdivision_subordinate O hO γ))
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
          (chosen_subdivision_source_eq O hO γ).symm)
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z)
          (chosen_subdivision_target_eq O hO γ).symm)).1 rfl
  have hexplicit_raw :
      normalized_subdivision_morphism O hO hinter S γ t u hu hx hy ≍
        subdivision_morphism O hO hinter S γ
          (t := t)
          (u := u)
          hu := by
    -- The explicit endpoint transports can be stripped in exactly the same way.
    exact
      (CategoryTheory.conj_eqToHom_iff_heq
        (normalized_subdivision_morphism O hO hinter S γ t u hu hx hy)
        (subdivision_morphism O hO hinter S γ
          (t := t)
          (u := u)
          hu)
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hx).symm
        (congrArg (fun z : X ↦ chosen_cover_object O hO S z) hy).symm).1 rfl
  have hchosen_ref :
      subdivision_morphism O hO hinter S γ
          (t := w)
          (u := vChosen)
          hvChosen ≍
        subdivision_morphism O hO hinter S γ
          (t := chosen_subdivision_points O hO γ)
          (u := chosen_subdivision_labels O hO γ)
          (chosen_subdivision_subordinate O hO γ) := by
  -- Send the chosen subdivision to the literal shared tuple produced above.
    exact subdivision_morphism_heq_of_refinement hO hinter S γ href_chosen
  have hshared_explicit :
      subdivision_morphism O hO hinter S γ
          (t := w)
          (u := vChosen)
          hvChosen ≍
        subdivision_morphism O hO hinter S γ
          (t := t)
          (u := u)
          hu := by
    obtain ⟨sigma, hsigma0, hsigma1, hsigmamono, hsigmaeq⟩ :=
      shared_tuple_breakpoint_cutpoints
        (t := t)
        (w := w)
        (hn := hn)
        (ht0 := ht0)
        (ht1 := ht1)
        (hw0 := hw0)
        (hw1 := hw1)
        (htmono := hmono)
        (hwmono := hwmono)
        (hcontains := hcontains)
    let vExplicit :=
      shared_tuple_cutpoint_labels u hn sigma hsigma0 hsigma1 hsigmamono
    have hvExplicit :
        ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (vExplicit k) := by
      -- Replace the unstable owner labels by the canonical cutpoint-block labels determined by
      -- `sigma`.
      simpa [vExplicit] using
        shared_tuple_cutpoint_block_subordinate
          (γ := γ)
          (t := t)
          (w := w)
          (hn := hn)
          (sigma := sigma)
          (hsigma0 := hsigma0)
          (hsigma1 := hsigma1)
          (hsigmamono := hsigmamono)
          (hsigmaeq := hsigmaeq)
          (hwmono := hwmono)
          (u := u)
          (hu := hu)
    have hshared_labels :
        subdivision_morphism O hO hinter S γ
            (t := w)
            (u := vChosen)
            hvChosen =
          subdivision_morphism O hO hinter S γ
            (t := w)
            (u := vExplicit)
            hvExplicit := by
      -- On the literal shared tuple `w`, only the breakpoint geometry matters; once the explicit
      -- cutpoint-block labels are in place, the chosen labels can be replaced segmentwise.
      exact subdivision_morphism_eq_of_same_points hO hinter S γ w vChosen vExplicit hvChosen hvExplicit
    rw [hshared_labels]
    -- Collapse the canonically labelled shared tuple block-by-block along the cutpoints recorded
    -- by `sigma`.
    exact
      subdivision_morphism_eq_of_cutpoint_blocks
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := t)
        (w := w)
        (hn := hn)
        (u := u)
        (hu := hu)
        (sigma := sigma)
        (hsigma0 := hsigma0)
        (hsigma1 := hsigma1)
        (hsigmamono := hsigmamono)
        (hsigmaeq := hsigmaeq)
        (hwmono := hwmono)
  have hcompare :
      chosen_subdivision_morphism O hO hinter S γ ≍
        normalized_subdivision_morphism O hO hinter S γ t u hu hx hy := by
    -- Compare both representatives only after they have both been normalized to the same literal
    -- breakpoint tuple; the remaining explicit-side step is now isolated in `hshared_explicit`.
    exact
      hchosen_raw.trans <|
        hchosen_ref.symm.trans <|
          hshared_explicit.trans hexplicit_raw.symm
  exact eq_of_heq hcompare
