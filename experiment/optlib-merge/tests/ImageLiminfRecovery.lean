/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Zichen Wang
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Order.Bounds.Image
import Mathlib.Order.LiminfLimsup
noncomputable section
open Set Topology Filter
namespace OptlibRecovery.ImageLiminf

structure real_liminf where
  x : ℕ → ℝ
  hx : BddBelow (range x)
  hxα : BddAbove (range (fun k => sInf {x n | n ≥ k}))

section
variable {f : ℕ → ℝ}
lemma sub_self (f : ℕ → ℝ) (k : ℕ) : ∀n ≥ k, f n ∈ {x | ∃n ≥ k, f n = x} := by
  intro n hn
  change f n ∈ f '' Ici k
  exact Set.mem_image_of_mem f hn

lemma f_sub (k : ℕ) : {y | ∃n ≥ k, f n = y} ⊆ range f := by
  change f '' Ici k ⊆ range f
  exact Set.image_subset_range f (Ici k)

lemma f_BddBelow (hf : BddBelow (range f)) (k : ℕ) :
    BddBelow {y | ∃n ≥ k, f n = y} := hf.mono (f_sub k)

lemma infle_of_le {y : ℝ} (hf : BddBelow (range f)) (H : ∀a ∈ range f, a ≤ y) :
    ∀k, sInf {x | ∃n ≥ k, f n = x} ≤ y := by
  intro k
  exact csInf_le_of_le (f_BddBelow hf k) (sub_self f k k le_rfl) (H _ (mem_range_self k))

lemma BddAbove_inf_BddAbove (hf : BddBelow (range f)) (h : BddAbove (range f)) :
    BddAbove (range fun k => sInf {x | ∃n ≥ k, f n = x}) :=
  BddAbove.range_mono f (fun k => csInf_le (f_BddBelow hf k) (sub_self f k k le_rfl)) h
end

def bounded_liminf {f : ℕ → ℝ} (hf₁ : BddBelow (range f)) (hf₂ : BddAbove (range f)) :
    real_liminf where
  x := f
  hx := hf₁
  hxα := BddAbove_inf_BddAbove hf₁ hf₂

noncomputable def real_liminf.α {self : real_liminf} :=
  fun k => sInf {self.x n | n ≥ k}

section
variable {A : real_liminf} (k : ℕ)
lemma A_sub : {y | ∃n ≥ k, A.x n = y} ⊆ range A.x := by
  change A.x '' Ici k ⊆ range A.x
  exact Set.image_subset_range A.x (Ici k)

lemma A_BddBelow : BddBelow {y | ∃n ≥ k, A.x n = y} := A.hx.mono (A_sub k)

lemma A_nonempty : {y | ∃n ≥ k, A.x n = y}.Nonempty := by
  change (A.x '' Ici k).Nonempty
  exact Set.image_nonempty.mpr Set.nonempty_Ici

lemma A_setisMono {b₁ b₂ : ℕ} (H : b₁ ≤ b₂) :
    {y | ∃n ≥ b₂, A.x n = y} ⊆ {y | ∃n ≥ b₁, A.x n = y} := by
  change A.x '' Ici b₂ ⊆ A.x '' Ici b₁
  exact Set.image_mono (Set.Ici_subset_Ici.mpr H)

lemma α_isMono : Monotone A.α := by
  intro i j hij
  exact csInf_le_csInf (A_BddBelow i) (A_nonempty j) (A_setisMono hij)

lemma A_converge : ∃y, y = (⨆i, A.α i) ∧ Tendsto A.α atTop (𝓝 y) :=
  ⟨⨆i, A.α i, rfl, tendsto_atTop_ciSup α_isMono A.hxα⟩

variable (A) in
noncomputable def lim_inf : ℝ := Exists.choose (A_converge (A := A))

variable (A) in
lemma lim_inf_def : Tendsto A.α atTop (𝓝 (lim_inf A)) :=
  (Exists.choose_spec (A_converge (A := A))).2

variable (A) in
lemma liminf_sup : lim_inf A = iSup A.α :=
  (Exists.choose_spec (A_converge (A := A))).1
end

variable (A) in
lemma liminf_ge : ∀n, lim_inf A ≥ A.α n := by
  rw [liminf_sup A]
  exact fun n => le_ciSup A.hxα n

-- This bridge uses conditionally complete real order, not a CompleteLattice instance.
-- No upper bound on the original sequence is needed.
private lemma filter_liminf_eq_tail_sup (A : real_liminf) :
    Filter.liminf A.x atTop = iSup A.α := by
  have he : {b : ℝ | ∀ᶠn in atTop, b ≤ A.x n} = ⋃k, Iic (A.α k) := by
    ext b
    simp only [mem_setOf_eq, mem_iUnion, mem_Iic, eventually_atTop]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, le_csInf (A_nonempty k) ?_⟩
      rintro y ⟨n, hn, rfl⟩
      exact hk n hn
    · rintro ⟨k, hk⟩
      refine ⟨k, fun n hn => ?_⟩
      exact hk.trans (csInf_le (A_BddBelow k) (sub_self A.x k n hn))
  rw [Filter.liminf_eq, he, sSup_iUnion_Iic]

lemma lim_inf_eq_filter_liminf (A : real_liminf) : lim_inf A = Filter.liminf A.x atTop := by
  rw [liminf_sup A, filter_liminf_eq_tail_sup A]
end OptlibRecovery.ImageLiminf
