/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicTopology.VanKampen.SubdivisionMorphism

/-!
# Decomposing a subdivision at a cutpoint

A cutpoint divides a path subdivision into a prefix and a suffix. Their
morphisms compose to the original morphism after identifying the endpoints.
This decomposition applies both to blocks in a refinement and to the two
halves of a concatenated path.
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

/-- Truncating a shared tuple at a chosen shared breakpoint produces the
literal prefix tuple seen by the recursive definition of `subdivision_morphism`. -/
noncomputable abbrev shared_tuple_prefix_points
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (k : Fin (N + 1)) :
    Fin (k.1 + 1) → I :=
  fun q ↦ w ⟨q.1, Nat.lt_of_lt_of_le q.is_lt (Nat.succ_le_of_lt k.is_lt)⟩

/-- Truncating the shared-tuple label family at the same breakpoint
keeps exactly the labels on the earlier shared intervals. -/
noncomputable abbrev shared_tuple_prefix_labels
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (k : Fin (N + 1)) :
    Fin k.1 → TopologicalSpace.IsOpenCover.Index O :=
  fun q ↦ v ⟨q.1, Nat.lt_of_lt_of_le q.is_lt (Nat.lt_succ_iff.mp k.is_lt)⟩

/-- Retaining only the suffix of a shared tuple starting at `a`
produces the literal terminal tuple from `a` to the global endpoint. -/
noncomputable abbrev shared_tuple_suffix_points
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (a : Fin (N + 1)) :
    Fin (N - a.1 + 1) → I :=
  fun q ↦
    w ⟨a.1 + q.1, by
      have hq : q.1 < N - a.1 + 1 := q.is_lt
      omega⟩

/-- The label family on a shared tuple restricts to the literal suffix
starting at `a`. -/
noncomputable abbrev shared_tuple_suffix_labels
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (a : Fin (N + 1)) :
    Fin (N - a.1) → TopologicalSpace.IsOpenCover.Index O :=
  fun q ↦
    v ⟨a.1 + q.1, by
      have hq : q.1 < N - a.1 := q.is_lt
      omega⟩

/-- The subordinacy witness on a shared tuple restricts to every
literal shared prefix. -/
theorem shared_tuple_prefix_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (k : Fin (N + 1)) :
    ∀ q : Fin k.1,
      Set.range
          (γ.subpath
            (shared_tuple_prefix_points w k q.castSucc)
            (shared_tuple_prefix_points w k q.succ)) ⊆
        O (shared_tuple_prefix_labels v k q) := by
  intro q
  -- Restricting to the literal prefix changes neither the `q`-th shared interval nor its label.
  simpa [shared_tuple_prefix_points, shared_tuple_prefix_labels] using
    hv ⟨q.1, Nat.lt_of_lt_of_le q.is_lt (Nat.lt_succ_iff.mp k.is_lt)⟩

/-- The subordinacy witness on a shared tuple also restricts to every
literal suffix. -/
theorem shared_tuple_suffix_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    ∀ q : Fin (N - a.1),
      Set.range
          (γ.subpath
            (shared_tuple_suffix_points w a q.castSucc)
            (shared_tuple_suffix_points w a q.succ)) ⊆
        O (shared_tuple_suffix_labels v a q) := by
  intro q z hz
  -- Restricting to the literal suffix again keeps the original shared interval and its label.
  rcases hz with ⟨s, rfl⟩
  exact
    (hv ⟨a.1 + q.1, by
      have hq : q.1 < N - a.1 := q.is_lt
      omega⟩) ⟨s, by
        have hsucc :
            (⟨a.1 + q.1 + 1, by
              have hq : q.1 < N - a.1 := q.is_lt
              omega⟩ : Fin (N + 1)) =
              ⟨a.1 + q.succ.1, by
                have hq : q.succ.1 < N - a.1 + 1 := q.succ.is_lt
                omega⟩ := by
          ext
          simp [Fin.succ, Nat.add_assoc]
        change
          (γ.subpath
            (w ⟨a.1 + q.1, by
              have hq : q.1 < N - a.1 := q.is_lt
              omega⟩)
            (w ⟨a.1 + q.1 + 1, by
              have hq : q.1 < N - a.1 := q.is_lt
              omega⟩)) s =
            (γ.subpath
              (shared_tuple_suffix_points w a q.castSucc)
              (shared_tuple_suffix_points w a q.succ)) s
        rw [hsucc]
        rfl⟩

/-- Taking the recursive prefix of the literal shared suffix starting at
`a.castSucc` gives exactly the suffix of the recursive ambient tuple starting at `a`. -/
private theorem shared_tuple_suffix_points_recursive_castSucc
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (a : Fin (N + 1)) :
    (fun q : Fin (N - a.1 + 1) ↦
      shared_tuple_suffix_points w a.castSucc ⟨q.1, by
        have ha' : a.castSucc.1 = a.1 := rfl
        omega⟩) =
      shared_tuple_suffix_points (fun r : Fin (N + 1) ↦ w r.castSucc) a := by
  -- Both tuples list the same ambient shared breakpoints from `a` up to the predecessor of the
  -- global terminal point.
  funext q
  simp [shared_tuple_suffix_points]

/-- The same cast-successor normalization holds for the label family on
literal shared suffixes. -/
private theorem shared_tuple_suffix_labels_recursive_castSucc
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (a : Fin (N + 1)) :
    (fun q : Fin (N - a.1) ↦
      shared_tuple_suffix_labels v a.castSucc ⟨q.1, by
        have ha' : a.castSucc.1 = a.1 := rfl
        omega⟩) =
      shared_tuple_suffix_labels (fun r : Fin N ↦ v r.castSucc) a := by
  -- Restricting the suffix after deleting the global terminal interval keeps exactly the same
  -- labels on the remaining shared intervals.
  funext q
  simp [shared_tuple_suffix_labels]

/-- The recursive call obtained by unfolding the literal shared suffix
starting at `a.castSucc` is exactly the literal shared suffix of the recursively truncated ambient
tuple starting at `a`. -/
private theorem subdivision_morphism_literal_suffix_step
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv :
      ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    subdivision_morphism O hO hinter S γ
        (t := fun q : Fin (N - a.1 + 1) ↦
          shared_tuple_suffix_points w a.castSucc ⟨q.1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩)
        (u := fun q : Fin (N - a.1) ↦
          shared_tuple_suffix_labels v a.castSucc ⟨q.1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩)
        (fun q : Fin (N - a.1) ↦
          shared_tuple_suffix_subordinate γ w v hv a.castSucc ⟨q.1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩) ≍
      subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points (fun r : Fin (N + 1) ↦ w r.castSucc) a)
        (u := shared_tuple_suffix_labels
          (fun r : Fin N ↦ v r.castSucc)
          a)
        (shared_tuple_suffix_subordinate
          γ
          (fun r : Fin (N + 1) ↦ w r.castSucc)
          (fun r : Fin N ↦ v r.castSucc)
          (fun r : Fin N ↦ hv r.castSucc)
          a) := by
  -- Normalize the recursive point and label tuples on the literal suffix by commuting the ambient
  -- `castSucc` through the suffix construction before comparing subdivision composites.
  exact
    subdivision_morphism_heq_of_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (t := fun q : Fin (N - a.1 + 1) ↦
        shared_tuple_suffix_points w a.castSucc ⟨q.1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩)
      (u := fun q : Fin (N - a.1) ↦
        shared_tuple_suffix_labels v a.castSucc ⟨q.1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩)
      (t' := shared_tuple_suffix_points (fun r : Fin (N + 1) ↦ w r.castSucc) a)
      (u' := shared_tuple_suffix_labels
        (fun r : Fin N ↦ v r.castSucc)
        a)
      (ht := shared_tuple_suffix_points_recursive_castSucc w a)
      (hu := shared_tuple_suffix_labels_recursive_castSucc v a)

/-- Taking the literal shared suffix from the initial breakpoint leaves
the point tuple unchanged. -/
theorem shared_tuple_suffix_points_zero_eq_self
    {N : ℕ}
    (w : Fin (N + 1) → I) :
    shared_tuple_suffix_points w 0 = w := by
  funext q
  simp [shared_tuple_suffix_points]
  rfl

/-- Taking the literal shared suffix from the initial breakpoint leaves
the label family unchanged. -/
theorem shared_tuple_suffix_labels_zero_eq_self
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O) :
    shared_tuple_suffix_labels v 0 = v := by
  funext q
  simp [shared_tuple_suffix_labels]
  rfl

/-- Replacing a shared tuple by its literal suffix starting at the
initial breakpoint does not change the subdivision composite. -/
theorem subdivision_morphism_suffix_zero_heq_self
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w 0)
        (u := shared_tuple_suffix_labels v 0)
        (shared_tuple_suffix_subordinate γ w v hv 0) ≍
      subdivision_morphism O hO hinter S γ
        (t := w)
        (u := v)
        hv := by
  -- Normalizing the zero suffix removes no breakpoints and no labels.
  exact
    subdivision_morphism_heq_of_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (t := shared_tuple_suffix_points w 0)
      (u := shared_tuple_suffix_labels v 0)
      (t' := w)
      (u' := v)
      (ht := shared_tuple_suffix_points_zero_eq_self w)
      (hu := shared_tuple_suffix_labels_zero_eq_self v)

/-- The initial point of the terminal literal suffix is the predecessor
of the global endpoint. -/
private theorem shared_tuple_terminal_suffix_zero_eq_prevlast
    {N : ℕ}
    (w : Fin (N + 2) → I) :
    shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)) 0 =
      w (Fin.castSucc (Fin.last N)) := by
  -- Evaluating the terminal suffix at its initial point keeps the predecessor of the global
  -- endpoint.
  change w ⟨N, by omega⟩ = w (Fin.castSucc (Fin.last N))
  congr 1

/-- The final point of the terminal literal suffix is the global
endpoint. -/
private theorem shared_tuple_terminal_suffix_last_eq_last
    {N : ℕ}
    (w : Fin (N + 2) → I) :
    shared_tuple_suffix_points
        w
        (Fin.castSucc (Fin.last N))
        ⟨1, by simp⟩ =
      w (Fin.last (N + 1)) := by
  -- The terminal suffix has exactly one interval, so its final point is the ambient final point.
  change w ⟨N + 1, by omega⟩ = w (Fin.last (N + 1))
  congr 1

/-- The unique label on the terminal literal suffix is the ambient final
interval label. -/
private theorem shared_tuple_terminal_suffix_label_eq_last
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O) :
    shared_tuple_suffix_labels
        v
        (Fin.castSucc (Fin.last N))
        ⟨0, by simp⟩ =
      v (Fin.last N) := by
  -- Restricting the label family to the terminal one-interval suffix keeps the last ambient
  -- interval label.
  change v ⟨N, by omega⟩ = v (Fin.last N)
  congr 1

/-- The terminal literal suffix contains exactly one interval. -/
private theorem shared_tuple_terminal_suffix_length_eq_one
    {N : ℕ} :
    N + 1 - (Fin.castSucc (Fin.last N)).1 = 1 := by
  -- The terminal suffix starts at the predecessor of the ambient endpoint, so only the last
  -- interval remains.
  simp

/-- After transporting the terminal literal suffix to the explicit
two-point index type `Fin 2`, its point tuple is exactly the ambient predecessor breakpoint
followed by the ambient endpoint. -/
private theorem shared_tuple_terminal_suffix_points_cast_eq
    {N : ℕ}
    (w : Fin (N + 2) → I) :
    (fun q : Fin 2 ↦
      shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
        (Fin.cast (by simp []) q)) =
      fun q : Fin 2 ↦
        if q = 0 then w (Fin.castSucc (Fin.last N)) else w (Fin.last (N + 1)) := by
  -- The transported terminal suffix has only its initial and terminal points.
  funext q
  fin_cases q
  · change
      shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)) 0 =
        w (Fin.castSucc (Fin.last N))
    exact shared_tuple_terminal_suffix_zero_eq_prevlast w
  · change
      shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)) ⟨1, by simp⟩ =
        w (Fin.last (N + 1))
    exact shared_tuple_terminal_suffix_last_eq_last w

/-- After transporting the terminal literal suffix label family to the
explicit one-interval index type `Fin 1`, it is the constant family with value the ambient final
label. -/
private theorem shared_tuple_terminal_suffix_labels_cast_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O) :
    (fun q : Fin 1 ↦
      shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
        (Fin.cast (by simp []) q)) =
      fun _ : Fin 1 ↦ v (Fin.last N) := by
  -- The transported terminal suffix has a single interval label, namely the ambient final one.
  funext q
  fin_cases q
  change
    shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)) ⟨0, by simp⟩ =
      v (Fin.last N)
  exact shared_tuple_terminal_suffix_label_eq_last v

/-- The ambient final subdivision interval is itself subordinate to the
cover label carried by the terminal literal suffix. -/
private theorem shared_tuple_terminal_suffix_subordinate_last
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    Set.range
        (γ.subpath
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))) ⊆
      O (v (Fin.last N)) := by
  -- This is exactly the final ambient subordinacy datum already stored in `hv`.
  exact hv (Fin.last N)

/-- Taking the recursive prefix of the literal shared prefix ending at
`k.succ` recovers the shorter literal shared prefix ending at `k`. -/
private theorem shared_tuple_prefix_points_castSucc
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (k : Fin N) :
    (fun q ↦ shared_tuple_prefix_points w k.succ q.castSucc) =
      shared_tuple_prefix_points w k.castSucc := by
  -- Both prefix tuples evaluate to the same ambient breakpoint on every index.
  funext q
  simp [shared_tuple_prefix_points]

/-- Truncating the recursive ambient prefix tuple at `a` gives exactly
the same literal shared prefix as truncating the original tuple at `a.castSucc`. -/
private theorem shared_tuple_prefix_points_recursive_castSucc
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (a : Fin (N + 1)) :
    shared_tuple_prefix_points (fun q ↦ w q.castSucc) a =
      shared_tuple_prefix_points w a.castSucc := by
  -- Both prefix tuples read off the same initial ambient breakpoints of `w`.
  funext q
  simp [shared_tuple_prefix_points]

/-- The recursive prefix of the label family on the literal shared
prefix ending at `k.succ` is exactly the shorter literal shared prefix label family ending at
`k`. -/
private theorem shared_tuple_prefix_labels_castSucc
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (k : Fin N) :
    (fun q ↦ shared_tuple_prefix_labels v k.succ q.castSucc) =
      shared_tuple_prefix_labels v k.castSucc := by
  -- The recursive prefix keeps precisely the labels on the earlier shared intervals.
  funext q
  simp [shared_tuple_prefix_labels]

/-- Truncating the recursive ambient label family at `a` gives exactly
the same literal shared-prefix labels as truncating the original family at `a.castSucc`. -/
private theorem shared_tuple_prefix_labels_recursive_castSucc
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (a : Fin (N + 1)) :
    shared_tuple_prefix_labels (fun q ↦ v q.castSucc) a =
      shared_tuple_prefix_labels v a.castSucc := by
  -- The recursive prefix keeps exactly the labels on the same initial shared intervals.
  funext q
  simp [shared_tuple_prefix_labels]

/-- Every literal shared suffix of a monotone shared tuple is still
monotone. -/
theorem shared_tuple_suffix_points_monotone
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (a : Fin (N + 1)) :
    Monotone (shared_tuple_suffix_points w a) := by
  -- Restricting a monotone breakpoint tuple to a terminal block preserves monotonicity.
  intro p q hpq
  simpa [shared_tuple_suffix_points] using hwmono (by
    change a.1 + p.1 ≤ a.1 + q.1
    omega)

/-- After unfolding the literal shared prefix ending at `k.succ`, the
recursive prefix term is heterogeneously equal to the subdivision composite of the shorter literal
shared prefix ending at `k`. -/
private theorem subdivision_morphism_shared_prefix_recursive_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (k : Fin N) :
    subdivision_morphism O hO hinter S γ
        (t := fun q ↦ shared_tuple_prefix_points w k.succ q.castSucc)
        (u := fun q ↦ shared_tuple_prefix_labels v k.succ q.castSucc)
        (fun q : Fin k.1 ↦ shared_tuple_prefix_subordinate γ w v hv k.succ q.castSucc) ≍
      subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w k.castSucc)
        (u := shared_tuple_prefix_labels v k.castSucc)
        (shared_tuple_prefix_subordinate γ w v hv k.castSucc) := by
  -- Normalize the recursively truncated point and label tuples back to the shorter literal shared
  -- prefix before comparing the two subdivision composites.
  exact
    subdivision_morphism_heq_of_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (t := fun q ↦ shared_tuple_prefix_points w k.succ q.castSucc)
      (u := fun q ↦ shared_tuple_prefix_labels v k.succ q.castSucc)
      (t' := shared_tuple_prefix_points w k.castSucc)
      (u' := shared_tuple_prefix_labels v k.castSucc)
      (ht := shared_tuple_prefix_points_castSucc w k)
      (hu := shared_tuple_prefix_labels_castSucc v k)

/-- The recursive prefix term obtained by unfolding the literal shared
prefix ending at `k.succ` is definitionally the same subdivision composite as the shorter literal
shared prefix ending at `k`. -/
private theorem subdivision_morphism_shared_prefix_recursive_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (k : Fin N) :
    subdivision_morphism O hO hinter S γ
        (t := fun q ↦ shared_tuple_prefix_points w k.succ q.castSucc)
        (u := fun q ↦ shared_tuple_prefix_labels v k.succ q.castSucc)
        (fun q : Fin k.1 ↦ shared_tuple_prefix_subordinate γ w v hv k.succ q.castSucc) =
      subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w k.castSucc)
        (u := shared_tuple_prefix_labels v k.castSucc)
        (shared_tuple_prefix_subordinate γ w v hv k.castSucc) := by
  -- The earlier heterogeneous comparison already identifies the two recursive prefix composites, so
  -- after normalizing their source and target objects they are equal.
  exact
    eq_of_heq <|
      subdivision_morphism_shared_prefix_recursive_heq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (hv := hv)
        (k := k)

/-- Unfolding `subdivision_morphism` on the literal shared prefix ending
at `k.succ` yields the earlier literal prefix followed by the terminal shared interval `k`. -/
theorem subdivision_morphism_prefix_decomposition_at_cutpoint
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (k : Fin N) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w k.succ)
        (u := shared_tuple_prefix_labels v k.succ)
        (shared_tuple_prefix_subordinate γ w v hv k.succ) =
      subdivision_morphism O hO hinter S γ
          (t := fun q ↦ shared_tuple_prefix_points w k.succ q.castSucc)
          (u := fun q ↦ shared_tuple_prefix_labels v k.succ q.castSucc)
          (fun q : Fin k.1 ↦ shared_tuple_prefix_subordinate γ w v hv k.succ q.castSucc) ≫
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_prefix_points w k.succ (Fin.castSucc (Fin.last k.1)))
          (shared_tuple_prefix_points w k.succ (Fin.last (k.1 + 1)))
          (shared_tuple_prefix_labels v k.succ (Fin.last k.1))
          (shared_tuple_prefix_subordinate γ w v hv k.succ (Fin.last k.1)) := by
  -- The longer literal prefix is definitionally the shorter prefix with the terminal shared
  -- interval `k` appended, so one recursive unfold gives the desired decomposition.
  rfl

/-- The recursively truncated literal shared suffix still ends at the
ambient predecessor of the global terminal breakpoint. -/
private theorem shared_tuple_recursive_tail_suffix_last_eq_prevlast
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (a : Fin (N + 1)) :
    shared_tuple_suffix_points
        (fun q : Fin (N + 1) ↦ w q.castSucc)
        a
        (Fin.last (N - a.1)) =
      w (Fin.castSucc (Fin.last N)) := by
  -- Evaluating the recursive tail suffix at its terminal point lands at the ambient predecessor
  -- of the global endpoint.
  change w ⟨a.1 + (Fin.last (N - a.1)).1, by omega⟩ = w (Fin.castSucc (Fin.last N))
  congr 1
  ext
  simp
  omega

/-- The target object of the recursively truncated literal shared suffix
is the chosen object at the ambient predecessor breakpoint. -/
private theorem shared_tuple_recursive_tail_suffix_endpoint_obj_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (a : Fin (N + 1)) :
    chosen_cover_object O hO S
        (γ
          (shared_tuple_suffix_points
            (fun q : Fin (N + 1) ↦ w q.castSucc)
            a
            (Fin.last (N - a.1)))) =
      chosen_cover_object O hO S
        (γ (w (Fin.castSucc (Fin.last N)))) := by
  -- Transport the terminal-point normalization through the chosen-object construction.
  simpa using
    congrArg
      (fun z : I ↦ chosen_cover_object O hO S (γ z))
      (shared_tuple_recursive_tail_suffix_last_eq_prevlast (w := w) (a := a))

/-- The interval-count of the ambient suffix starting at `a.castSucc`
agrees with the interval-count of the recursively truncated suffix starting at `a`. -/
private theorem shared_tuple_castSucc_suffix_length_eq
    {N : ℕ}
    (a : Fin (N + 1)) :
    N + 1 - a.castSucc.1 = N - a.1 + 1 := by
  have ha' : a.castSucc.1 = a.1 := rfl
  omega

/-- The terminal interval index of the recursively truncated suffix can be
viewed as the terminal interval index of the ambient suffix starting at `a.castSucc`. -/
private noncomputable abbrev ambient_suffix_terminal_interval
    {N : ℕ}
    (a : Fin (N + 1)) :
    Fin (N + 1 - a.castSucc.1) :=
  Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm (Fin.last (N - a.1))

/-- The terminal point index of the recursively truncated suffix can be
viewed as the terminal point index of the ambient suffix starting at `a.castSucc`. -/
private noncomputable abbrev ambient_suffix_terminal_point
    {N : ℕ}
    (a : Fin (N + 1)) :
    Fin (N + 1 - a.castSucc.1 + 1) :=
  Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
    (Fin.last (N - a.1 + 1))

/-- The successor of the casted terminal recursive interval index is the
same point index as the casted terminal point of the ambient suffix. -/
private theorem ambient_suffix_terminal_point_succ_eq
    {N : ℕ}
    (a : Fin (N + 1)) :
    ((Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
      (Fin.last (N - a.1))).succ) =
      Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
        (Fin.last (N - a.1 + 1)) := by
  -- Both expressions describe the final point of the ambient suffix after one recursive unfold.
  ext
  simp only [Fin.val_succ, Fin.val_cast, Fin.val_last]

/-- The casted terminal interval, terminal point, and terminal label of
the ambient suffix `shared_tuple_suffix_points w a.castSucc` are exactly the ambient predecessor
point, ambient endpoint, and ambient last label. -/
private theorem ambient_suffix_terminal_segment_data
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (a : Fin (N + 1)) :
    shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc =
        w (Fin.castSucc (Fin.last N)) ∧
      shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a) =
        w (Fin.last (N + 1)) ∧
      shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a) =
        v (Fin.last N) := by
  have ha' : a.castSucc.1 = a.1 := rfl
  have hinterval :
      (ambient_suffix_terminal_interval a).1 = N - a.1 := by
    simp [ambient_suffix_terminal_interval]
  have hpoint :
      (ambient_suffix_terminal_point a).1 = N - a.1 + 1 := by
    simp only [ambient_suffix_terminal_point, Fin.val_cast, Fin.val_last]
  constructor
  · -- Evaluating the casted terminal interval of the ambient suffix lands at the predecessor of
    -- the global endpoint.
    change w ⟨a.castSucc.1 + (ambient_suffix_terminal_interval a).1, by omega⟩ =
      w (Fin.castSucc (Fin.last N))
    have hindex :
        (⟨a.castSucc.1 + (ambient_suffix_terminal_interval a).1, by omega⟩ : Fin (N + 2)) =
          Fin.castSucc (Fin.last N) := by
      ext
      calc
        a.castSucc.1 + (ambient_suffix_terminal_interval a).1 = a.1 + (N - a.1) := by
          omega
        _ = N := Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)
        _ = (Fin.castSucc (Fin.last N)).1 := rfl
    exact congrArg w hindex
  constructor
  · -- Evaluating the casted terminal point of the ambient suffix lands at the global endpoint.
    change w ⟨a.castSucc.1 + (ambient_suffix_terminal_point a).1, by omega⟩ =
      w (Fin.last (N + 1))
    have hindex :
        (⟨a.castSucc.1 + (ambient_suffix_terminal_point a).1, by omega⟩ : Fin (N + 2)) =
          Fin.last (N + 1) := by
      ext
      calc
        a.castSucc.1 + (ambient_suffix_terminal_point a).1 = a.1 + (N - a.1 + 1) := by
          omega
        _ = (a.1 + (N - a.1)) + 1 := by omega
        _ = N + 1 := by rw [Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)]
        _ = (Fin.last (N + 1)).1 := rfl
    exact congrArg w hindex
  · -- The terminal interval of the ambient suffix inherits exactly the ambient final label.
    change v ⟨a.castSucc.1 + (ambient_suffix_terminal_interval a).1, by omega⟩ = v (Fin.last N)
    have hindex :
        (⟨a.castSucc.1 + (ambient_suffix_terminal_interval a).1, by omega⟩ : Fin (N + 1)) =
          Fin.last N := by
      ext
      calc
        a.castSucc.1 + (ambient_suffix_terminal_interval a).1 = a.1 + (N - a.1) := by
          omega
        _ = N := Nat.add_sub_of_le (Nat.le_of_lt_succ a.is_lt)
        _ = (Fin.last N).1 := rfl
    exact congrArg v hindex

/-- After one unfold of the ambient literal suffix subdivision, the
terminal local factor is the ambient final local segment with the recursive-tail endpoint transport
made explicit. -/
private theorem ambient_suffix_terminal_segment_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    local_subpath_morphism O hO hinter S γ
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
        (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc
          (ambient_suffix_terminal_interval a)) ≍
      eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (a := a)) ≫
        local_subpath_morphism O hO hinter S γ
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))
          (v (Fin.last N))
          (hv (Fin.last N)) := by
  obtain ⟨hleft, hright, hlabel⟩ := ambient_suffix_terminal_segment_data w v a
  have hraw :
      local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
          (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (ambient_suffix_terminal_interval a)) ≍
        local_subpath_morphism O hO hinter S γ
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))
          (v (Fin.last N))
          (hv (Fin.last N)) := by
    -- Normalize the ambient suffix's terminal local factor to the literal ambient final segment.
    exact local_subpath_morphism_heq_of_eq hO hinter S γ hleft hright hlabel
  -- Reinsert exactly the recursive-tail endpoint transport needed by the preceding recursive
  -- suffix composite.
  exact
    (CategoryTheory.heq_eqToHom_comp_iff
      (local_subpath_morphism O hO hinter S γ
        (w (Fin.castSucc (Fin.last N)))
        (w (Fin.last (N + 1)))
        (v (Fin.last N))
        (hv (Fin.last N)))
      (local_subpath_morphism O hO hinter S γ
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
        (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc
          (ambient_suffix_terminal_interval a)))
        (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (a := a))).2 hraw

/-- Unfolding the ambient literal suffix starting at `a.castSucc`
exposes the recursive ambient-suffix call followed by its terminal local factor. -/
private theorem ambient_suffix_recursive_endpoint_obj_eq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (a : Fin (N + 1)) :
    chosen_cover_object O hO S
        (γ
          ((fun q : Fin (N - a.1 + 1) ↦
            shared_tuple_suffix_points w a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩) (Fin.last (N - a.1)))) =
      chosen_cover_object O hO S
        (γ
          (shared_tuple_suffix_points w a.castSucc
            (ambient_suffix_terminal_interval a).castSucc)) := by
  have hleft :
      ((fun q : Fin (N - a.1 + 1) ↦
        shared_tuple_suffix_points w a.castSucc ⟨q.1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩) (Fin.last (N - a.1))) =
        w (Fin.castSucc (Fin.last N)) := by
    -- The recursive ambient-suffix call still ends at the predecessor of the global endpoint.
    simpa [shared_tuple_suffix_points] using
      (shared_tuple_recursive_tail_suffix_last_eq_prevlast (w := w) (a := a))
  have hright :
      shared_tuple_suffix_points w a.castSucc
          (ambient_suffix_terminal_interval a).castSucc =
        w (Fin.castSucc (Fin.last N)) :=
    (ambient_suffix_terminal_segment_data (w := w) (v := v) (a := a)).1
  -- Both midpoint objects come from the same ambient predecessor breakpoint.
  exact
    congrArg
      (fun z : I ↦ chosen_cover_object O hO S (γ z))
      (hleft.trans hright.symm)

/-- Rewriting the ambient suffix interval count into explicit succ form
turns one unfold of `subdivision_morphism` into the raw recursive-tail decomposition. -/
private theorem ambient_suffix_eq_def_succ
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w a.castSucc)
        (u := shared_tuple_suffix_labels v a.castSucc)
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc) ≍
      subdivision_morphism O hO hinter S γ
          (t := fun q : Fin (N - a.1 + 1) ↦
            shared_tuple_suffix_points w a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩)
          (u := fun q : Fin (N - a.1) ↦
            shared_tuple_suffix_labels v a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩)
          (fun q : Fin (N - a.1) ↦
            shared_tuple_suffix_subordinate γ w v hv a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩) ≫
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc
            ((Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
              (Fin.last (N - a.1))).castSucc))
          (shared_tuple_suffix_points w a.castSucc
            (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
              (Fin.last (N - a.1 + 1))))
          (shared_tuple_suffix_labels v a.castSucc
            (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
              (Fin.last (N - a.1))))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
              (Fin.last (N - a.1)))) := by
  let tCast : Fin (N - a.1 + 1 + 1) → I := fun q ↦
    shared_tuple_suffix_points w a.castSucc ⟨q.1, by
      have ha' : a.castSucc.1 = a.1 := rfl
      omega⟩
  let uCast : Fin (N - a.1 + 1) → TopologicalSpace.IsOpenCover.Index O := fun q ↦
    shared_tuple_suffix_labels v a.castSucc ⟨q.1, by
      have ha' : a.castSucc.1 = a.1 := rfl
      omega⟩
  have hcast :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w a.castSucc)
          (u := shared_tuple_suffix_labels v a.castSucc)
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc) ≍
        subdivision_morphism O hO hinter S γ
          (t := tCast)
          (u := uCast)
          (fun q : Fin (N - a.1 + 1) ↦
            shared_tuple_suffix_subordinate γ w v hv a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩) := by
    -- Transport the ambient suffix call to the exact recursive input length before unfolding it.
    have ht :
        shared_tuple_suffix_points w a.castSucc =
          fun q ↦ tCast (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a)) q) := by
      funext q
      simp [tCast]
    have hu :
        shared_tuple_suffix_labels v a.castSucc =
          fun q ↦ uCast (Fin.cast (shared_tuple_castSucc_suffix_length_eq a) q) := by
      funext q
      simp [uCast]
    exact
      subdivision_morphism_heq_of_cast_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (hn := shared_tuple_castSucc_suffix_length_eq a)
        (ht := ht)
        (hu := hu)
  -- Once the input length is normalized, a single unfold exposes the recursive tail and the
  -- terminal local factor in exactly the desired raw shape.
  have hterminal :
      local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc ⟨N - a.1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩)
          (shared_tuple_suffix_points w a.castSucc ⟨N - a.1 + 1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩)
          (shared_tuple_suffix_labels v a.castSucc ⟨N - a.1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩)
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc ⟨N - a.1, by
            have ha' : a.castSucc.1 = a.1 := rfl
            omega⟩) ≍
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc
            ((Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
              (Fin.last (N - a.1))).castSucc))
          (shared_tuple_suffix_points w a.castSucc
            (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
              (Fin.last (N - a.1 + 1))))
          (shared_tuple_suffix_labels v a.castSucc
            (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
              (Fin.last (N - a.1))))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
              (Fin.last (N - a.1)))) := by
    -- The direct terminal indices of the casted model are exactly the packaged cast expressions.
    exact
      local_subpath_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (a := shared_tuple_suffix_points w a.castSucc ⟨N - a.1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩)
        (a' := shared_tuple_suffix_points w a.castSucc
          ((Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
            (Fin.last (N - a.1))).castSucc))
        (b := shared_tuple_suffix_points w a.castSucc ⟨N - a.1 + 1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩)
        (b' := shared_tuple_suffix_points w a.castSucc
          (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
            (Fin.last (N - a.1 + 1))))
        (i := shared_tuple_suffix_labels v a.castSucc ⟨N - a.1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩)
        (i' := shared_tuple_suffix_labels v a.castSucc
          (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
            (Fin.last (N - a.1))))
        (by
          apply congrArg (shared_tuple_suffix_points w a.castSucc)
          ext
          simp [])
        (by
          apply congrArg (shared_tuple_suffix_points w a.castSucc)
          ext
          simp only [Fin.val_cast, Fin.val_last])
        (by
          apply congrArg (shared_tuple_suffix_labels v a.castSucc)
          ext
          simp [])
  have hmid :
      chosen_cover_object O hO S
          (γ
            ((fun q : Fin (N - a.1 + 1) ↦
              shared_tuple_suffix_points w a.castSucc ⟨q.1, by
                have ha' : a.castSucc.1 = a.1 := rfl
                omega⟩) (Fin.last (N - a.1)))) =
        chosen_cover_object O hO S
          (γ
            (shared_tuple_suffix_points w a.castSucc
              ((Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
                (Fin.last (N - a.1))).castSucc))) := by
    -- The recursive tail and the packaged terminal factor meet at the same ambient predecessor
    -- breakpoint.
    exact
      ambient_suffix_recursive_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (a := a)
  have htarget :
      chosen_cover_object O hO S
          (γ
            (shared_tuple_suffix_points w a.castSucc ⟨N - a.1 + 1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩)) =
        chosen_cover_object O hO S
          (γ
            (shared_tuple_suffix_points w a.castSucc
              (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
                (Fin.last (N - a.1 + 1))))) := by
    -- The two endpoint presentations are the same terminal point of the ambient suffix.
    have hend :
        shared_tuple_suffix_points w a.castSucc ⟨N - a.1 + 1, by
          have ha' : a.castSucc.1 = a.1 := rfl
          omega⟩ =
          shared_tuple_suffix_points w a.castSucc
            (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
              (Fin.last (N - a.1 + 1))) := by
      apply congrArg (shared_tuple_suffix_points w a.castSucc)
      ext
      simp only [Fin.val_cast, Fin.val_last]
    exact congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) hend
  exact
    hcast.trans <|
      (CategoryTheory.heq_comp
        rfl
        hmid
        htarget
        HEq.rfl
        hterminal).trans <|
        (by
          rfl)

/-- The raw terminal local factor of the ambient suffix is the same
local morphism as the packaged ambient terminal factor. -/
private theorem ambient_suffix_raw_terminal_factor_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    local_subpath_morphism O hO hinter S γ
        (shared_tuple_suffix_points w a.castSucc
          ((Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
            (Fin.last (N - a.1))).castSucc))
        (shared_tuple_suffix_points w a.castSucc
          (Fin.cast (congrArg Nat.succ (shared_tuple_castSucc_suffix_length_eq a).symm)
            (Fin.last (N - a.1 + 1))))
        (shared_tuple_suffix_labels v a.castSucc
          (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
            (Fin.last (N - a.1))))
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc
          (Fin.cast (shared_tuple_castSucc_suffix_length_eq a).symm
            (Fin.last (N - a.1)))) ≍
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
          (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (ambient_suffix_terminal_interval a)) := by
  -- The raw terminal factor is just the packaged terminal factor with the casts written out.
  simp [ambient_suffix_terminal_interval, ambient_suffix_terminal_point]

/-- After the ambient suffix has been unfolded, the only remaining
mismatch is the recursive-endpoint transport inserted in front of the packaged ambient terminal
factor. -/
private theorem ambient_suffix_terminal_transport_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    local_subpath_morphism O hO hinter S γ
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
        (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc
          (ambient_suffix_terminal_interval a)) ≍
      eqToHom (ambient_suffix_recursive_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (a := a)) ≫
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
          (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (ambient_suffix_terminal_interval a)) := by
  -- Reinsert the recursive-endpoint transport in front of the already normalized ambient terminal
  -- factor.
  exact
    (CategoryTheory.heq_eqToHom_comp_iff
      (local_subpath_morphism O hO hinter S γ
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
        (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc
          (ambient_suffix_terminal_interval a)))
      (local_subpath_morphism O hO hinter S γ
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
        (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
        (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc
          (ambient_suffix_terminal_interval a)))
      (ambient_suffix_recursive_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (a := a))).2 HEq.rfl

/-- Unfolding the ambient literal suffix starting at `a.castSucc`
exposes the recursive ambient-suffix call, the midpoint transport to the ambient terminal segment,
and then the ambient terminal local factor itself. -/
private theorem ambient_suffix_subdivision_unfold_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w a.castSucc)
        (u := shared_tuple_suffix_labels v a.castSucc)
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc) ≍
      subdivision_morphism O hO hinter S γ
          (t := fun q : Fin (N - a.1 + 1) ↦
            shared_tuple_suffix_points w a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩)
          (u := fun q : Fin (N - a.1) ↦
            shared_tuple_suffix_labels v a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩)
          (fun q : Fin (N - a.1) ↦
            shared_tuple_suffix_subordinate γ w v hv a.castSucc ⟨q.1, by
              have ha' : a.castSucc.1 = a.1 := rfl
              omega⟩) ≫
        eqToHom (ambient_suffix_recursive_endpoint_obj_eq
          (hO := hO)
          (S := S)
          (γ := γ)
          (w := w)
          (v := v)
          (a := a)) ≫
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
          (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (ambient_suffix_terminal_interval a)) := by
  have hraw :=
    ambient_suffix_eq_def_succ
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := v)
      (hv := hv)
      (a := a)
  have hraw_terminal :=
    ambient_suffix_raw_terminal_factor_heq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := v)
      (hv := hv)
      (a := a)
  have hterminal :=
    ambient_suffix_terminal_transport_heq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := v)
      (hv := hv)
      (a := a)
  -- First expose the exact recursive tail, then package only the terminal factor through the
  -- recursive endpoint transport.
  exact
    hraw.trans <|
      (CategoryTheory.heq_comp rfl rfl rfl HEq.rfl hraw_terminal).trans <|
        CategoryTheory.heq_comp rfl
          (ambient_suffix_recursive_endpoint_obj_eq
            (hO := hO)
            (S := S)
            (γ := γ)
            (w := w)
            (v := v)
            (a := a))
          rfl
          HEq.rfl
          hterminal

/-- The recursive-tail literal shared suffix followed by the ambient last
local segment is exactly the ambient literal shared suffix. -/
private theorem subdivision_morphism_suffix_append_last_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points
          (fun q : Fin (N + 1) ↦ w q.castSucc)
          a)
        (u := shared_tuple_suffix_labels
          (fun q : Fin N ↦ v q.castSucc)
          a)
        (shared_tuple_suffix_subordinate
          γ
          (fun q : Fin (N + 1) ↦ w q.castSucc)
          (fun q : Fin N ↦ v q.castSucc)
          (fun q : Fin N ↦ hv q.castSucc)
          a) ≫
        eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
          (hO := hO)
          (S := S)
          (γ := γ)
          (w := w)
          (a := a)) ≫
        local_subpath_morphism O hO hinter S γ
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))
          (v (Fin.last N))
          (hv (Fin.last N)) ≍
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w a.castSucc)
        (u := shared_tuple_suffix_labels v a.castSucc)
        (shared_tuple_suffix_subordinate γ w v hv a.castSucc) := by
  have hunfold :=
    ambient_suffix_subdivision_unfold_heq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := v)
      (hv := hv)
      (a := a)
  have hstep :=
    subdivision_morphism_literal_suffix_step
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := v)
      (hv := hv)
      (a := a)
  have hterminal_compare :
      eqToHom (ambient_suffix_recursive_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (a := a)) ≫
        local_subpath_morphism O hO hinter S γ
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_interval a).castSucc)
          (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))
          (shared_tuple_suffix_labels v a.castSucc (ambient_suffix_terminal_interval a))
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc
            (ambient_suffix_terminal_interval a)) ≍
      eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
        (hO := hO)
        (S := S)
        (γ := γ)
        (w := w)
        (a := a)) ≫
        local_subpath_morphism O hO hinter S γ
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))
          (v (Fin.last N))
          (hv (Fin.last N)) := by
    -- The packaged terminal factor already compares to the ambient final segment; removing the
    -- ambient recursive-endpoint transport leaves exactly the target terminal factor.
    exact
      (ambient_suffix_terminal_transport_heq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (hv := hv)
        (a := a)).symm.trans <|
        ambient_suffix_terminal_segment_heq
          (hO := hO)
          (hinter := hinter)
          (S := S)
          (γ := γ)
          (w := w)
          (v := v)
          (hv := hv)
          (a := a)
  have hterminal_target :
      chosen_cover_object O hO S
          (γ (shared_tuple_suffix_points w a.castSucc (ambient_suffix_terminal_point a))) =
        chosen_cover_object O hO S
          (γ (w (Fin.last (N + 1)))) := by
    -- The packaged ambient suffix endpoint is the global terminal breakpoint.
    exact
      congrArg
        (fun z : I ↦ chosen_cover_object O hO S (γ z))
        (ambient_suffix_terminal_segment_data (w := w) (v := v) (a := a)).2.1
  -- Normalize the recursive tail on the left and the ambient suffix on the right to the same
  -- one-step suffix decomposition.
  exact
    (CategoryTheory.heq_comp rfl
      (congrArg
        (fun z : I ↦ chosen_cover_object O hO S (γ z))
        (congrArg
          (fun f : Fin (N - a.1 + 1) → I ↦ f (Fin.last (N - a.1)))
          (shared_tuple_suffix_points_recursive_castSucc w a))).symm
      hterminal_target.symm
      hstep.symm
      hterminal_compare.symm).trans hunfold.symm

/-- If the reassembly theorem already holds for the tuple obtained by
dropping the global terminal breakpoint, then composing that recursive factorization with the
ambient last interval yields the reassembly theorem at the corresponding ambient cutpoint. -/
private theorem subdivision_morphism_literal_cutpoint_reassembly_step_of_tail
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (a : Fin (N + 1))
    (htail :
      subdivision_morphism O hO hinter S γ
          (t := fun q : Fin (N + 1) ↦ w q.castSucc)
          (u := fun q : Fin N ↦ v q.castSucc)
          (fun q : Fin N ↦ hv q.castSucc) ≍
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points (fun q : Fin (N + 1) ↦ w q.castSucc) a)
            (u := shared_tuple_prefix_labels
              (fun q : Fin N ↦ v q.castSucc)
              a)
            (shared_tuple_prefix_subordinate
              γ
              (fun q : Fin (N + 1) ↦ w q.castSucc)
              (fun q : Fin N ↦ v q.castSucc)
              (fun q : Fin N ↦ hv q.castSucc)
              a) ≫
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_suffix_points
              (fun q : Fin (N + 1) ↦ w q.castSucc)
              a)
            (u := shared_tuple_suffix_labels
              (fun q : Fin N ↦ v q.castSucc)
              a)
            (shared_tuple_suffix_subordinate
              γ
              (fun q : Fin (N + 1) ↦ w q.castSucc)
              (fun q : Fin N ↦ v q.castSucc)
              (fun q : Fin N ↦ hv q.castSucc)
              a)) :
    subdivision_morphism O hO hinter S γ
        (t := w)
        (u := v)
        hv ≍
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points w a.castSucc)
          (u := shared_tuple_prefix_labels v a.castSucc)
          (shared_tuple_prefix_subordinate γ w v hv a.castSucc) ≫
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w a.castSucc)
          (u := shared_tuple_suffix_labels v a.castSucc)
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc) := by
  let prefixTail :=
    subdivision_morphism O hO hinter S γ
      (t := shared_tuple_prefix_points (fun q : Fin (N + 1) ↦ w q.castSucc) a)
      (u := shared_tuple_prefix_labels (fun q : Fin N ↦ v q.castSucc) a)
      (shared_tuple_prefix_subordinate
        γ
        (fun q : Fin (N + 1) ↦ w q.castSucc)
        (fun q : Fin N ↦ v q.castSucc)
        (fun q : Fin N ↦ hv q.castSucc)
        a)
  let suffixTail :=
    subdivision_morphism O hO hinter S γ
      (t := shared_tuple_suffix_points (fun q : Fin (N + 1) ↦ w q.castSucc) a)
      (u := shared_tuple_suffix_labels (fun q : Fin N ↦ v q.castSucc) a)
      (shared_tuple_suffix_subordinate
        γ
        (fun q : Fin (N + 1) ↦ w q.castSucc)
        (fun q : Fin N ↦ v q.castSucc)
        (fun q : Fin N ↦ hv q.castSucc)
        a)
  let localLast :=
    local_subpath_morphism O hO hinter S γ
      (w (Fin.castSucc (Fin.last N)))
      (w (Fin.last (N + 1)))
      (v (Fin.last N))
      (hv (Fin.last N))
  have hunfold :
      subdivision_morphism O hO hinter S γ
          (t := w)
          (u := v)
          hv ≍
        subdivision_morphism O hO hinter S γ
            (t := fun q : Fin (N + 1) ↦ w q.castSucc)
            (u := fun q : Fin N ↦ v q.castSucc)
            (fun q : Fin N ↦ hv q.castSucc) ≫
          localLast := by
    -- Unfold the ambient subdivision once to expose the recursive tail and the last local factor.
    simp [localLast, subdivision_morphism]
  have hlocal_transport :
      localLast ≍
        eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
          (hO := hO)
          (S := S)
          (γ := γ)
          (w := w)
          (a := a)) ≫
          localLast := by
    -- The only extra data needed after the recursive tail is the endpoint transport into the
    -- ambient final segment.
    exact
      (CategoryTheory.heq_eqToHom_comp_iff
        localLast
        localLast
        (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
          (hO := hO)
          (S := S)
          (γ := γ)
          (w := w)
          (a := a))).2 HEq.rfl
  have htail_comp :
      subdivision_morphism O hO hinter S γ
          (t := fun q : Fin (N + 1) ↦ w q.castSucc)
          (u := fun q : Fin N ↦ v q.castSucc)
          (fun q : Fin N ↦ hv q.castSucc) ≫
          localLast ≍
        (prefixTail ≫ suffixTail) ≫
          (eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
            (hO := hO)
            (S := S)
            (γ := γ)
            (w := w)
            (a := a)) ≫
            localLast) := by
    -- Right-whisker the recursive factorization by the transported ambient final segment.
    exact
      CategoryTheory.heq_comp
        rfl
        (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
          (hO := hO)
          (S := S)
          (γ := γ)
          (w := w)
          (a := a)).symm
        rfl
        htail
        hlocal_transport
  have hsuffix :
      suffixTail ≫
          eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
            (hO := hO)
            (S := S)
            (γ := γ)
            (w := w)
            (a := a)) ≫
          localLast ≍
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w a.castSucc)
          (u := shared_tuple_suffix_labels v a.castSucc)
          (shared_tuple_suffix_subordinate γ w v hv a.castSucc) := by
    -- The transported recursive tail plus the ambient final segment is exactly the ambient suffix.
    exact
      subdivision_morphism_suffix_append_last_heq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (hv := hv)
        (a := a)
  have hprefix :
      prefixTail ≍
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points w a.castSucc)
          (u := shared_tuple_prefix_labels v a.castSucc)
          (shared_tuple_prefix_subordinate γ w v hv a.castSucc) := by
    -- The recursive prefix reads exactly the same literal shared prefix of the ambient tuple.
    exact
      subdivision_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := shared_tuple_prefix_points (fun q : Fin (N + 1) ↦ w q.castSucc) a)
        (u := shared_tuple_prefix_labels (fun q : Fin N ↦ v q.castSucc) a)
        (t' := shared_tuple_prefix_points w a.castSucc)
        (u' := shared_tuple_prefix_labels v a.castSucc)
        (ht := shared_tuple_prefix_points_recursive_castSucc w a)
        (hu := shared_tuple_prefix_labels_recursive_castSucc v a)
  have hsuffix_whisker :
      prefixTail ≫
          (suffixTail ≫
            eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
              (hO := hO)
              (S := S)
              (γ := γ)
              (w := w)
              (a := a)) ≫
            localLast) ≍
        prefixTail ≫
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_suffix_points w a.castSucc)
            (u := shared_tuple_suffix_labels v a.castSucc)
            (shared_tuple_suffix_subordinate γ w v hv a.castSucc) := by
    have hprefix_suffix_mid :
        chosen_cover_object O hO S
            (γ
              (shared_tuple_prefix_points
                (fun q : Fin (N + 1) ↦ w q.castSucc)
                a
                (Fin.last a.1))) =
          chosen_cover_object O hO S
            (γ
              (shared_tuple_suffix_points
                (fun q : Fin (N + 1) ↦ w q.castSucc)
                a
                0)) := by
      -- The recursive prefix ends where the recursive suffix begins.
      simp [shared_tuple_prefix_points, shared_tuple_suffix_points]
    have hsuffix_target :
        chosen_cover_object O hO S
            (γ (w (Fin.last (N + 1)))) =
          chosen_cover_object O hO S
            (γ
              (shared_tuple_suffix_points
                w
                a.castSucc
                (Fin.last (N + 1 - a.castSucc.1)))) := by
      -- The ambient suffix still ends at the global terminal breakpoint.
      have hsuffix_last :
          shared_tuple_suffix_points
              w
              a.castSucc
              (Fin.last (N + 1 - a.castSucc.1)) =
            w (Fin.last (N + 1)) := by
        change
          w ⟨a.castSucc.1 + (Fin.last (N + 1 - a.castSucc.1)).1, by
            have hq : (Fin.last (N + 1 - a.castSucc.1)).1 < N + 1 - a.castSucc.1 + 1 :=
              (Fin.last (N + 1 - a.castSucc.1)).is_lt
            omega⟩ =
            w (Fin.last (N + 1))
        congr 1
        ext
        simp
      exact congrArg (fun z : I ↦ chosen_cover_object O hO S (γ z)) hsuffix_last.symm
    -- Whisker the suffix collapse by the already-fixed recursive prefix.
    exact CategoryTheory.heq_comp rfl hprefix_suffix_mid hsuffix_target HEq.rfl hsuffix
  have hprefix_whisker :
      prefixTail ≫
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_suffix_points w a.castSucc)
            (u := shared_tuple_suffix_labels v a.castSucc)
            (shared_tuple_suffix_subordinate γ w v hv a.castSucc) ≍
        subdivision_morphism O hO hinter S γ
            (t := shared_tuple_prefix_points w a.castSucc)
            (u := shared_tuple_prefix_labels v a.castSucc)
            (shared_tuple_prefix_subordinate γ w v hv a.castSucc) ≫
          subdivision_morphism O hO hinter S γ
            (t := shared_tuple_suffix_points w a.castSucc)
            (u := shared_tuple_suffix_labels v a.castSucc)
            (shared_tuple_suffix_subordinate γ w v hv a.castSucc) := by
    -- Finally rewrite the recursive prefix to the ambient literal prefix.
    exact CategoryTheory.heq_comp rfl rfl rfl hprefix HEq.rfl
  have htail_assoc :
      subdivision_morphism O hO hinter S γ
          (t := fun q : Fin (N + 1) ↦ w q.castSucc)
          (u := fun q : Fin N ↦ v q.castSucc)
          (fun q : Fin N ↦ hv q.castSucc) ≫
          localLast ≍
        prefixTail ≫
          (suffixTail ≫
            eqToHom (shared_tuple_recursive_tail_suffix_endpoint_obj_eq
              (hO := hO)
              (S := S)
              (γ := γ)
              (w := w)
              (a := a)) ≫
            localLast) := by
    -- Reassociate the right-hand side so the suffix collapse can be whiskered cleanly.
    exact htail_comp.trans (heq_of_eq (Category.assoc _ _ _))
  exact hunfold.trans <| htail_assoc.trans <| hsuffix_whisker.trans hprefix_whisker

/-- The terminal interval exposed by decomposing the literal prefix at
the penultimate breakpoint is exactly the ambient final local segment. -/
private theorem terminal_prefix_last_local_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
      local_subpath_morphism O hO hinter S γ
          (shared_tuple_prefix_points w (Fin.last N).succ (Fin.castSucc (Fin.last N)))
          (shared_tuple_prefix_points w (Fin.last N).succ (Fin.last (N + 1)))
          (shared_tuple_prefix_labels v (Fin.last N).succ (Fin.last N))
          (shared_tuple_prefix_subordinate γ w v hv (Fin.last N).succ (Fin.last N)) ≍
      local_subpath_morphism O hO hinter S γ
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))
          (v (Fin.last N))
          (hv (Fin.last N)) := by
  -- The terminal interval of the literal prefix is exactly the ambient final shared interval.
  exact
    local_subpath_morphism_heq_of_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (ha := by
        change w ⟨N, by omega⟩ = w (Fin.castSucc (Fin.last N))
        congr 1)
      (hb := by
        change w ⟨N + 1, by omega⟩ = w (Fin.last (N + 1))
        congr 1)
      (hi := by
        change v ⟨N, by omega⟩ = v (Fin.last N)
        congr 1)

/-- The recursive factor appearing in the terminal ambient-suffix
specialization is already the identity morphism. -/
private theorem terminal_suffix_recursive_factor_eq_id
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := fun q : Fin 1 ↦
          shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)) ⟨q.1, by omega⟩)
        (u := fun q : Fin 0 ↦
          shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)) ⟨q.1, by omega⟩)
        (fun q : Fin 0 ↦
          shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N)) ⟨q.1, by omega⟩) =
      𝟙 _ := by
  -- The terminal suffix has no recursive subintervals left, so the recursive factor is the base
  -- case of `subdivision_morphism`.
  rfl

/-- The raw terminal indices `⟨N, _⟩`, `⟨N + 1, _⟩`, and `⟨N, _⟩`
appearing after one-step simplification of the terminal suffix are the canonical ambient final
segment data. -/
private theorem terminal_suffix_raw_index_local_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    local_subpath_morphism O hO hinter S γ
        (w ⟨N, by omega⟩)
        (w ⟨N + 1, by omega⟩)
        (v ⟨N, by omega⟩)
        (hv ⟨N, by omega⟩) ≍
      local_subpath_morphism O hO hinter S γ
        (w (Fin.castSucc (Fin.last N)))
        (w (Fin.last (N + 1)))
        (v (Fin.last N))
        (hv (Fin.last N)) := by
  -- The simplified raw terminal indices are definitionally the predecessor breakpoint, the global
  -- endpoint, and the ambient last label.
  exact
    local_subpath_morphism_heq_of_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (ha := by
        change w ⟨N, by omega⟩ = w (Fin.castSucc (Fin.last N))
        congr 1)
      (hb := by
        change w ⟨N + 1, by omega⟩ = w (Fin.last (N + 1))
        congr 1)
      (hi := by
        change v ⟨N, by omega⟩ = v (Fin.last N)
        congr 1)

/-- The explicit `Fin 2` / `Fin 1` model of the terminal literal suffix
still lies in the ambient final cover member. -/
private theorem terminal_literal_suffix_explicit_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    ∀ q : Fin 1,
      Set.range
          (γ.subpath
            ((fun r : Fin 2 ↦
              if r = 0 then w (Fin.castSucc (Fin.last N)) else w (Fin.last (N + 1))) q.castSucc)
            ((fun r : Fin 2 ↦
              if r = 0 then w (Fin.castSucc (Fin.last N)) else w (Fin.last (N + 1))) q.succ)) ⊆
        O ((fun _ : Fin 1 ↦ v (Fin.last N)) q) := by
  intro q
  -- The explicit terminal model has only one interval, which is exactly the ambient final
  -- interval already controlled by `hv`.
  fin_cases q
  simpa [Path.subpath] using shared_tuple_terminal_suffix_subordinate_last γ w v hv

/-- The hidden terminal-suffix interval count coming from
`Fin.castSucc (Fin.last N)` is definitionally the ordinary subtraction `N + 1 - N`. -/
private theorem terminal_literal_suffix_hidden_length_eq
    {N : ℕ} :
    N + 1 - (Fin.castSucc (Fin.last N)).1 = N + 1 - N := by
  rfl

/-- After transporting the terminal literal suffix to the canonical
one-interval `Fin 2` / `Fin 1` model, the unique interval is still subordinate to the ambient
final cover member. -/
private theorem terminal_literal_suffix_canonical_subordinate
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    ∀ q : Fin 1,
      Set.range
          (γ.subpath
            ((fun r : Fin 2 ↦
              shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) r)) q.castSucc)
            ((fun r : Fin 2 ↦
              shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) r)) q.succ)) ⊆
        O ((fun q : Fin 1 ↦
          shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
            (Fin.cast (by simp []) q)) q) := by
  intro q
  -- Transport the hidden terminal suffix data to the canonical one-interval model before reading
  -- off the unique subordinate interval.
  simpa [shared_tuple_terminal_suffix_length_eq_one] using
    shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))
      (Fin.cast (by simp []) q)

/-- The hidden terminal literal suffix call is heterogeneously equal to
the canonical one-interval `Fin 2` / `Fin 1` model obtained by transporting its index length. -/
private theorem terminal_literal_suffix_hidden_to_canonical_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)))
        (u := shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)))
        (shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))) ≍
      subdivision_morphism O hO hinter S γ
        (t := fun r : Fin 2 ↦
          shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
            (Fin.cast (by simp []) r))
        (u := fun q : Fin 1 ↦
          shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
            (Fin.cast (by simp []) q))
        (terminal_literal_suffix_canonical_subordinate γ w v hv) := by
  -- Transport the hidden suffix length to the explicit one-interval length before comparing the
  -- recursive applications themselves.
  have ht :
      shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)) =
        fun q ↦
          (fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
            (Fin.cast
              (congrArg Nat.succ (shared_tuple_terminal_suffix_length_eq_one : _)) q) := by
    funext q
    simp []
  have hu :
      shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)) =
        fun q ↦
          (fun r : Fin 1 ↦
            shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
            (Fin.cast (shared_tuple_terminal_suffix_length_eq_one : _) q) := by
    funext q
    simp []
  exact
    subdivision_morphism_heq_of_cast_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (hn := shared_tuple_terminal_suffix_length_eq_one)
      (ht := ht)
      (hu := hu)

/-- The terminal literal suffix can be transported once and for all to
the explicit one-interval subdivision on `Fin 2` / `Fin 1`. -/
private theorem terminal_literal_suffix_cast_bridge
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)))
        (u := shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)))
        (shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))) ≍
    subdivision_morphism O hO hinter S γ
        (t := fun q : Fin 2 ↦
          if q = 0 then w (Fin.castSucc (Fin.last N)) else w (Fin.last (N + 1)))
        (u := fun _ : Fin 1 ↦ v (Fin.last N))
        (terminal_literal_suffix_explicit_subordinate γ w v hv) := by
  -- First move the hidden terminal suffix to the canonical one-interval model.
  have hcanonical :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)))
          (u := shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)))
          (shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))) ≍
        subdivision_morphism O hO hinter S γ
          (t := fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
          (u := fun q : Fin 1 ↦
            shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) q))
          (terminal_literal_suffix_canonical_subordinate γ w v hv) := by
    exact terminal_literal_suffix_hidden_to_canonical_heq hO hinter S γ w v hv
  have hexplicit :
      subdivision_morphism O hO hinter S γ
          (t := fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
          (u := fun q : Fin 1 ↦
            shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) q))
          (terminal_literal_suffix_canonical_subordinate γ w v hv) ≍
        subdivision_morphism O hO hinter S γ
          (t := fun q : Fin 2 ↦
            if q = 0 then w (Fin.castSucc (Fin.last N)) else w (Fin.last (N + 1)))
          (u := fun _ : Fin 1 ↦ v (Fin.last N))
          (terminal_literal_suffix_explicit_subordinate γ w v hv) := by
    -- Then rewrite the canonical point and label tuples to the explicit endpoint-normalized
    -- presentation.
    exact
      subdivision_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (ht := shared_tuple_terminal_suffix_points_cast_eq w)
        (hu := shared_tuple_terminal_suffix_labels_cast_eq v)
  exact hcanonical.trans hexplicit

/-- The terminal literal suffix is a one-interval subdivision whose
single recursive unfold is the ambient final local segment. -/
private theorem terminal_literal_suffix_raw_unfold_heq_last_local
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)))
        (u := shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)))
        (shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))) ≍
      local_subpath_morphism O hO hinter S γ
        (w (Fin.castSucc (Fin.last N)))
        (w (Fin.last (N + 1)))
        (v (Fin.last N))
        (hv (Fin.last N)) := by
  have hcanonical :
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)))
          (u := shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)))
          (shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))) ≍
        subdivision_morphism O hO hinter S γ
          (t := fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
          (u := fun q : Fin 1 ↦
            shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) q))
          (terminal_literal_suffix_canonical_subordinate γ w v hv) := by
    exact terminal_literal_suffix_hidden_to_canonical_heq hO hinter S γ w v hv
  have hone :
      subdivision_morphism O hO hinter S γ
          (t := fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
          (u := fun q : Fin 1 ↦
            shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) q))
          (terminal_literal_suffix_canonical_subordinate γ w v hv) ≍
        local_subpath_morphism O hO hinter S γ
          ((fun r : Fin 2 ↦
              shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) r)) 0)
          ((fun r : Fin 2 ↦
              shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) r))
            (Fin.last 1))
          ((fun q : Fin 1 ↦
              shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) q))
            (Fin.last 0))
          (terminal_literal_suffix_canonical_subordinate γ w v hv (Fin.last 0)) := by
    -- The canonical terminal model has exactly one interval.
    exact
      subdivision_morphism_single_interval_heq_local
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (t := fun r : Fin 2 ↦
          shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
            (Fin.cast (by simp []) r))
        (u := fun q : Fin 1 ↦
          shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
            (Fin.cast (by simp []) q))
        (hu := terminal_literal_suffix_canonical_subordinate γ w v hv)
  have hlocal :
      local_subpath_morphism O hO hinter S γ
          ((fun r : Fin 2 ↦
              shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) r)) 0)
          ((fun r : Fin 2 ↦
              shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) r))
            (Fin.last 1))
          ((fun q : Fin 1 ↦
              shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
                (Fin.cast (by simp []) q))
            (Fin.last 0))
          (terminal_literal_suffix_canonical_subordinate γ w v hv (Fin.last 0)) ≍
        local_subpath_morphism O hO hinter S γ
          (w (Fin.castSucc (Fin.last N)))
          (w (Fin.last (N + 1)))
          (v (Fin.last N))
          (hv (Fin.last N)) := by
    -- Normalize the canonical endpoints and label to the ambient final local segment.
    have hstart :
        ((fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r)) 0) =
          w (Fin.castSucc (Fin.last N)) := by
      simpa using congrArg (fun f : Fin 2 → I ↦ f 0) (shared_tuple_terminal_suffix_points_cast_eq w)
    have hend :
        ((fun r : Fin 2 ↦
            shared_tuple_suffix_points w (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) r))
          (Fin.last 1)) =
          w (Fin.last (N + 1)) := by
      simpa using
        congrArg
          (fun f : Fin 2 → I ↦ f (Fin.last 1))
          (shared_tuple_terminal_suffix_points_cast_eq w)
    have hlabel :
        ((fun q : Fin 1 ↦
            shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N))
              (Fin.cast (by simp []) q))
          (Fin.last 0)) =
          v (Fin.last N) := by
      simpa using
        congrArg
          (fun f : Fin 1 → TopologicalSpace.IsOpenCover.Index O ↦ f (Fin.last 0))
          (shared_tuple_terminal_suffix_labels_cast_eq v)
    exact
      local_subpath_morphism_heq_of_eq
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        hstart
        hend
        hlabel
  exact hcanonical.trans (hone.trans hlocal)

/-- The final local segment in the terminal prefix decomposition agrees
with the one-interval terminal literal suffix subdivision. -/
private theorem terminal_literal_suffix_subdivision_heq_last_local
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 2) → I)
    (v : Fin (N + 1) → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin (N + 1), Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
      local_subpath_morphism O hO hinter S γ
          (shared_tuple_prefix_points w (Fin.last N).succ (Fin.castSucc (Fin.last N)))
          (shared_tuple_prefix_points w (Fin.last N).succ (Fin.last (N + 1)))
          (shared_tuple_prefix_labels v (Fin.last N).succ (Fin.last N))
          (shared_tuple_prefix_subordinate γ w v hv (Fin.last N).succ (Fin.last N)) ≍
      subdivision_morphism O hO hinter S γ
        (t := shared_tuple_suffix_points w (Fin.castSucc (Fin.last N)))
        (u := shared_tuple_suffix_labels v (Fin.castSucc (Fin.last N)))
        (shared_tuple_suffix_subordinate γ w v hv (Fin.castSucc (Fin.last N))) := by
  -- Compare both sides to the same ambient final local segment.
  exact
    (terminal_prefix_last_local_heq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (w := w)
      (v := v)
      (hv := hv)).trans <|
      (terminal_literal_suffix_raw_unfold_heq_last_local
        (hO := hO)
        (hinter := hinter)
        (S := S)
        (γ := γ)
        (w := w)
        (v := v)
        (hv := hv)).symm

/-- Splitting a literal shared subdivision at a nonterminal ambient
cutpoint factors the full subdivision composite as the literal prefix up to that cutpoint followed
by the literal suffix starting there. -/
theorem subdivision_morphism_literal_nonterminal_cutpoint_reassembly_heq
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k))
    (kPoint : Fin (N + 1))
    (hk : kPoint ≠ Fin.last N) :
    subdivision_morphism O hO hinter S γ
        (t := w)
        (u := v)
        hv ≍
      subdivision_morphism O hO hinter S γ
          (t := shared_tuple_prefix_points w kPoint)
          (u := shared_tuple_prefix_labels v kPoint)
          (shared_tuple_prefix_subordinate γ w v hv kPoint) ≫
        subdivision_morphism O hO hinter S γ
          (t := shared_tuple_suffix_points w kPoint)
          (u := shared_tuple_suffix_labels v kPoint)
          (shared_tuple_suffix_subordinate γ w v hv kPoint) := by
  cases N with
  | zero =>
      exfalso
      fin_cases kPoint
      exact hk rfl
  | succ N =>
      cases kPoint using Fin.lastCases with
      | last =>
          exfalso
          exact hk rfl
      | cast a =>
          cases a using Fin.lastCases with
          | last =>
            -- The cutpoint is the penultimate ambient breakpoint, so the suffix is the terminal
            -- one-interval block and the prefix is the recursively truncated ambient tuple.
            have hfull :
                subdivision_morphism O hO hinter S γ
                    (t := w)
                    (u := v)
                    hv =
                  subdivision_morphism O hO hinter S γ
                      (t := fun q ↦
                        shared_tuple_prefix_points w (Fin.last N).succ q.castSucc)
                      (u := fun q ↦
                        shared_tuple_prefix_labels v (Fin.last N).succ q.castSucc)
                      (fun q : Fin N ↦
                        shared_tuple_prefix_subordinate γ w v hv (Fin.last N).succ q.castSucc) ≫
                    local_subpath_morphism O hO hinter S γ
                      (shared_tuple_prefix_points w (Fin.last N).succ (Fin.castSucc (Fin.last N)))
                      (shared_tuple_prefix_points w (Fin.last N).succ (Fin.last (N + 1)))
                      (shared_tuple_prefix_labels v (Fin.last N).succ (Fin.last N))
                      (shared_tuple_prefix_subordinate γ w v hv (Fin.last N).succ
                        (Fin.last N)) := by
              -- Unfold the full subdivision once at the global terminal interval, then rewrite the
              -- resulting prefix decomposition by expanding the literal prefix data directly.
              exact
                  subdivision_morphism_prefix_decomposition_at_cutpoint
                    (hO := hO)
                    (hinter := hinter)
                    (S := S)
                    (γ := γ)
                    (w := w)
                    (v := v)
                    (hv := hv)
                    (k := Fin.last N)
            have hprefix :
                subdivision_morphism O hO hinter S γ
                    (t := fun q ↦
                      shared_tuple_prefix_points w (Fin.last N).succ q.castSucc)
                    (u := fun q ↦
                      shared_tuple_prefix_labels v (Fin.last N).succ q.castSucc)
                    (fun q : Fin N ↦
                      shared_tuple_prefix_subordinate γ w v hv (Fin.last N).succ q.castSucc) =
                  subdivision_morphism O hO hinter S γ
                    (t := shared_tuple_prefix_points w (Fin.last N).castSucc)
                    (u := shared_tuple_prefix_labels v (Fin.last N).castSucc)
                    (shared_tuple_prefix_subordinate γ w v hv (Fin.last N).castSucc) := by
              -- The recursive prefix created by the unfold is exactly the literal shared prefix
              -- ending at the penultimate point.
              simpa using
                subdivision_morphism_shared_prefix_recursive_eq
                  (hO := hO)
                  (hinter := hinter)
                  (S := S)
                  (γ := γ)
                  (w := w)
                  (v := v)
                  (hv := hv)
                  (k := Fin.last N)
            have hsuffix :
                local_subpath_morphism O hO hinter S γ
                    (shared_tuple_prefix_points w (Fin.last N).succ (Fin.castSucc (Fin.last N)))
                    (shared_tuple_prefix_points w (Fin.last N).succ (Fin.last (N + 1)))
                    (shared_tuple_prefix_labels v (Fin.last N).succ (Fin.last N))
                    (shared_tuple_prefix_subordinate γ w v hv (Fin.last N).succ
                      (Fin.last N)) ≍
                  subdivision_morphism O hO hinter S γ
                    (t := shared_tuple_suffix_points w (Fin.last N).castSucc)
                    (u := shared_tuple_suffix_labels v (Fin.last N).castSucc)
                    (shared_tuple_suffix_subordinate γ w v hv (Fin.last N).castSucc) := by
              -- Consume the dedicated terminal-suffix comparison in the exact morphism shape
              -- needed by the penultimate-cutpoint branch.
              exact
                terminal_literal_suffix_subdivision_heq_last_local
                  (hO := hO)
                  (hinter := hinter)
                  (S := S)
                  (γ := γ)
                  (w := w)
                  (v := v)
                  (hv := hv)
            have hsuffix_target :
                chosen_cover_object O hO S
                    (γ (shared_tuple_prefix_points w (Fin.last N).succ (Fin.last (N + 1)))) =
                  chosen_cover_object O hO S
                    (γ
                      (shared_tuple_suffix_points w (Fin.last N).castSucc
                        (Fin.last (N + 1 - (Fin.last N).castSucc.1)))) := by
              have hprefix_last :
                  shared_tuple_prefix_points w (Fin.last N).succ (Fin.last (N + 1)) =
                    w (Fin.last (N + 1)) := by
                -- The literal prefix ending at the global terminal point still evaluates to the
                -- global terminal breakpoint there.
                change
                  w ⟨(Fin.last (N + 1)).1, by
                    exact
                      Nat.lt_of_lt_of_le
                        (Fin.last (N + 1)).is_lt
                        (Nat.succ_le_of_lt (Fin.last N).succ.is_lt)⟩ =
                    w (Fin.last (N + 1))
                congr 1
              have hsuffix_last :
                  shared_tuple_suffix_points w (Fin.last N).castSucc
                      (Fin.last (N + 1 - (Fin.last N).castSucc.1)) =
                    w (Fin.last (N + 1)) := by
                -- The terminal literal suffix ends at the ambient terminal breakpoint.
                change
                  w ⟨(Fin.last N).castSucc.1 +
                      (Fin.last (N + 1 - (Fin.last N).castSucc.1)).1, by omega⟩ =
                    w (Fin.last (N + 1))
                congr 1
                ext
                simp
              -- Both second factors land at the same chosen global endpoint object.
              exact
                congrArg
                  (fun z : I ↦ chosen_cover_object O hO S (γ z))
                  (hprefix_last.trans hsuffix_last.symm)
            exact
              hfull.heq.trans <|
                CategoryTheory.heq_comp rfl rfl hsuffix_target hprefix.heq hsuffix
          | cast b =>
            -- The strictly earlier cutpoint is handled by the recursive theorem on the truncated
            -- ambient tuple, then lifted back by the dedicated one-step tail reassembly theorem.
            exact
              subdivision_morphism_literal_cutpoint_reassembly_step_of_tail
                (hO := hO)
                (hinter := hinter)
                (S := S)
                (γ := γ)
                (w := w)
                (v := v)
                (hv := hv)
                (a := b.castSucc)
                (htail := subdivision_morphism_literal_nonterminal_cutpoint_reassembly_heq
                  (hO := hO)
                  (hinter := hinter)
                  (S := S)
                  (γ := γ)
                  (w := fun q : Fin (N + 1) ↦ w q.castSucc)
                  (v := fun q : Fin N ↦ v q.castSucc)
                  (hv := fun q : Fin N ↦ hv q.castSucc)
                  (kPoint := b.castSucc)
                  (hk := by
                    intro h
                    apply b.castSucc_ne_last
                    simp at h))

/-- The literal shared prefix ending at the global terminal point is the
entire shared tuple. -/
theorem shared_tuple_prefix_points_last_eq_self
    {N : ℕ}
    (w : Fin (N + 1) → I) :
    shared_tuple_prefix_points w (Fin.last N) = w := by
  -- Reading the literal prefix up to the terminal point keeps every breakpoint of the tuple.
  funext q
  simp [shared_tuple_prefix_points]

/-- The literal shared-prefix label family ending at the global terminal
point is the full label family. -/
theorem shared_tuple_prefix_labels_last_eq_self
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    {N : ℕ}
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O) :
    shared_tuple_prefix_labels v (Fin.last N) = v := by
  -- Truncating the labels at the terminal point does not discard any interval labels.
  funext q
  simp [shared_tuple_prefix_labels]

/-- Replacing a shared tuple by the literal prefix ending at its terminal
point does not change the resulting subdivision composite. -/
theorem subdivision_morphism_prefix_last_heq_self
    {O : ι → TopologicalSpace.Opens (TopCat.of X)}
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : TopologicalSpace.IsOpenCover.ClosedUnderNonemptyFiniteIntersections O)
    (S : Cocone (fundamental_groupoid_cover_diagram O))
    {x y : X} (γ : Path x y)
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (v : Fin N → TopologicalSpace.IsOpenCover.Index O)
    (hv : ∀ k : Fin N, Set.range (γ.subpath (w k.castSucc) (w k.succ)) ⊆ O (v k)) :
    subdivision_morphism O hO hinter S γ
        (t := shared_tuple_prefix_points w (Fin.last N))
        (u := shared_tuple_prefix_labels v (Fin.last N))
        (shared_tuple_prefix_subordinate γ w v hv (Fin.last N)) ≍
      subdivision_morphism O hO hinter S γ
        (t := w)
        (u := v)
        hv := by
  -- Normalize the literal terminal prefix back to the original shared tuple and label family.
  exact
    subdivision_morphism_heq_of_eq
      (hO := hO)
      (hinter := hinter)
      (S := S)
      (γ := γ)
      (t := shared_tuple_prefix_points w (Fin.last N))
      (u := shared_tuple_prefix_labels v (Fin.last N))
      (t' := w)
      (u' := v)
      (ht := shared_tuple_prefix_points_last_eq_self w)
      (hu := shared_tuple_prefix_labels_last_eq_self v)

/-- Every literal shared prefix of a monotone shared tuple is still
monotone. -/
theorem shared_tuple_prefix_points_monotone
    {N : ℕ}
    (w : Fin (N + 1) → I)
    (hwmono : Monotone w)
    (k : Fin (N + 1)) :
    Monotone (shared_tuple_prefix_points w k) := by
  -- Restricting a monotone breakpoint tuple to an initial segment preserves monotonicity.
  intro a b hab
  simpa [shared_tuple_prefix_points] using hwmono hab
