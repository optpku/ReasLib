/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Defs

/-!
# Upper bounds for images

A greatest element of a function's image bounds every value of the function on the
domain set. In a nonempty directed preorder, boundedness above of the image is
preserved by changing the function at finitely many points.
-/

/-- If `b` is the greatest value in the image of `s` under `f`, then `f x ≤ b`
for every `x ∈ s`. -/
public theorem IsGreatest.le_of_mem_image {α β : Type*} [LE β] {f : α → β} {s : Set α} {b : β}
    (h : IsGreatest (f '' s) b) {x : α} (hx : x ∈ s) : f x ≤ b :=
  h.2 (Set.mem_image_of_mem f hx)

/-- If `f` has bounded-above image on `s` and `g` agrees with `f` on `s` outside
a finite set `t`, then `g` also has bounded-above image on `s`. -/
public theorem BddAbove.image_of_eqOn_sdiff {α β : Type*} [Preorder β] [IsDirectedOrder β]
    [Nonempty β] {f g : α → β} {s t : Set α}
    (hf : BddAbove (f '' s)) (ht : t.Finite) (hfg : Set.EqOn g f (s \ t)) :
    BddAbove (g '' s) := by
  have hoff : BddAbove (g '' (s \ t)) := by
    rw [hfg.image_eq]
    exact BddAbove.mono (Set.image_mono Set.sdiff_subset) hf
  have hexceptions : BddAbove (g '' t) := (ht.image g).bddAbove
  refine BddAbove.mono ?_ (bddAbove_union.mpr ⟨hoff, hexceptions⟩)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxt : x ∈ t
  · exact Or.inr (Set.mem_image_of_mem g hxt)
  · exact Or.inl (Set.mem_image_of_mem g ⟨hx, hxt⟩)
