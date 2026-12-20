/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Complex.LogLift
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Connected.Clopen

section

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology

private theorem continuous_sign_separator {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (⟨f x, 2 * g x - 1⟩ : ℂ)) := by
  have h' : Continuous (fun x => (f x : ℂ) + ((2 * g x - 1 : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  convert h' using 1
  funext x
  exact (Complex.re_add_im (⟨f x, 2 * g x - 1⟩ : ℂ)).symm

theorem not_disconnected_zero_level_of_continuous_logarithms
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : IsPreconnected {x | 0 < f x}) (hn : IsPreconnected {x | f x < 0})
    {a b : X} (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 1)
    (haP : a ∈ closure {x | 0 < f x}) (hbP : b ∈ closure {x | 0 < f x})
    (haN : a ∈ closure {x | f x < 0}) (hbN : b ∈ closure {x | f x < 0})
    (hlog : ∃ L : C(X, ℂ), ∀ x, Complex.exp (L x) =
      (⟨f x, 2 * g x - 1⟩ : ℂ)) : False := by
  obtain ⟨L, hL⟩ := hlog
  let h : X → ℂ := fun x => ⟨f x, 2 * g x - 1⟩
  have hc : Continuous h := continuous_sign_separator hf hg
  have ha : h a = -Complex.I := by apply Complex.ext <;> simp [h, hfa, hga]
  have hb : h b = Complex.I := by apply Complex.ext <;> norm_num [h, hfb, hgb]
  have hpslit (x) (hx : 0 < f x) : h x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hx)
  have hnslit (x) (hx : f x < 0) : -h x ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by change 0 < -(f x); linarith))
  have hIa : h a ∈ Complex.slitPlane := by rw [ha]; simp [Complex.mem_slitPlane_iff]
  have hIb : h b ∈ Complex.slitPlane := by rw [hb]; simp [Complex.mem_slitPlane_iff]
  have hnIa : -h a ∈ Complex.slitPlane := by rw [ha, neg_neg]; simp [Complex.mem_slitPlane_iff]
  have hnIb : -h b ∈ Complex.slitPlane := by rw [hb]; simp [Complex.mem_slitPlane_iff]
  have hpab := Complex.sub_log_eq_of_mem_closure (c := 1) hp L.continuous hc
    (fun x => by rw [one_mul]; exact hL x) hpslit haP hbP hIa hIb
  have hnab := Complex.sub_log_eq_of_mem_closure (c := -1) hn L.continuous hc.neg
    (fun x => by rw [neg_one_mul, Pi.neg_apply, neg_neg]; exact hL x) hnslit haN hbN hnIa hnIb
  have heq : Complex.log (h a) - Complex.log (-h a) =
      Complex.log (h b) - Complex.log (-h b) := by
    linear_combination hnab - hpab
  rw [ha, hb, neg_neg, Complex.log_neg_I, Complex.log_I] at heq
  have him := congrArg Complex.im heq
  norm_num at him
  linarith [Real.pi_pos]

theorem Continuous.isPreconnected_zero_level_of_sign_connectedness
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℝ} (hf : Continuous f)
    (hp : IsPreconnected {x | 0 < f x}) (hn : IsPreconnected {x | f x < 0})
    (hclosure : {x | f x = 0} ⊆ closure {x | 0 < f x} ∩ closure {x | f x < 0}) :
    IsPreconnected {x | f x = 0} := by
  have hZ : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hZ).mpr
  intro A B hA hB hcover hdisj
  by_contra hnot
  have hnot' := not_or.mp hnot
  obtain ⟨a, hfa, haA⟩ := Set.not_subset.mp hnot'.1
  obtain ⟨b, hfb, hbB⟩ := Set.not_subset.mp hnot'.2
  have haB : a ∈ B := (hcover hfa).resolve_left haA
  have hbA : b ∈ A := (hcover hfb).resolve_right hbB
  obtain ⟨g, hgA, hgB, _⟩ := exists_continuous_zero_one_of_isClosed hA hB hdisj
  let h : X → ℂ := fun x => ⟨f x, 2 * g x - 1⟩
  have hh : Continuous h := continuous_sign_separator hf g.continuous
  have hne (x : X) : h x ≠ 0 := by
    intro hx
    have hfx : f x = 0 := congrArg Complex.re hx
    have hgx : 2 * g x - 1 = 0 := congrArg Complex.im hx
    rcases hcover hfx with hxA | hxB
    · have hg0 : g x = 0 := hgA hxA
      rw [hg0] at hgx
      norm_num at hgx
    · have hg1 : g x = 1 := hgB hxB
      rw [hg1] at hgx
      norm_num at hgx
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.existsUnique_continuous_log_lift hh hne a
    (Complex.log (h a)) (Complex.exp_log (hne a))
  have hcA := hclosure hfb
  have hcB := hclosure hfa
  exact not_disconnected_zero_level_of_continuous_logarithms hf g.continuous hp hn hfb hfa
    (hgA hbA) (hgB haB) hcA.1 hcB.1 hcA.2 hcB.2 ⟨L, hL⟩

theorem Continuous.isPreconnected_level_of_sign_connectedness
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℝ} (hf : Continuous f) (c : ℝ)
    (hp : IsPreconnected {x | c < f x}) (hn : IsPreconnected {x | f x < c})
    (hclosure : {x | f x = c} ⊆ closure {x | c < f x} ∩ closure {x | f x < c}) :
    IsPreconnected {x | f x = c} := by
  have h := Continuous.isPreconnected_zero_level_of_sign_connectedness
    (hf.sub (continuous_const (y := c)))
    (by simpa only [Pi.sub_apply, sub_pos] using hp)
    (by simpa only [Pi.sub_apply, sub_neg] using hn)
    (by simpa only [Pi.sub_apply, sub_eq_zero, sub_pos, sub_neg] using hclosure)
  simpa only [Pi.sub_apply, sub_eq_zero] using h

end DifferentialGeometry.Topology

end

end
