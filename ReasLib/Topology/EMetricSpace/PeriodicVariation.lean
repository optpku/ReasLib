/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Variation over one period

A change of base point splits a period into two pieces and reverses
their order. This also proves invariance under monotone lifts of degree one.
-/

public section

open Set Function

namespace Function.Periodic

variable {X : Type*} [PseudoEMetricSpace X] {f : ℝ → X} {p : ℝ}

theorem eVariationOn_add (hf : Periodic f p) (a b : ℝ) :
    eVariationOn f (Icc (a + p) (b + p)) = eVariationOn f (Icc a b) := by
  let e := OrderIso.addRight p
  have h := eVariationOn.comp_eq_of_monotoneOn f e (e.monotone.monotoneOn (Icc a b))
  rw [e.image_Icc, show f ∘ e = f from funext hf] at h
  exact h.symm

theorem eVariationOn_period (hf : Periodic f p) (hp : 0 < p) (a : ℝ) :
    eVariationOn f (Icc a (a + p)) = eVariationOn f (Icc 0 p) := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hp a 0
  let r := a - n • p
  have hr : r ∈ Icc (0 : ℝ) p := by simpa [r] using Ico_subset_Icc_self hn
  have h₁ := eVariationOn.Icc_add_Icc f hr.2 (le_add_of_nonneg_left hr.1) (mem_univ p)
  have h₂ := eVariationOn.Icc_add_Icc f hr.1 hr.2 (mem_univ r)
  simp only [univ_inter] at h₁ h₂
  have h₃ := hf.eVariationOn_add 0 r
  rw [zero_add] at h₃
  have ht := (hf.zsmul n).eVariationOn_add r (r + p)
  rw [add_right_comm r p, show r + n • p = a from sub_add_cancel _ _] at ht
  rw [ht, ← h₁, h₃, add_comm, h₂]

theorem eVariationOn_comp_of_monotone (hf : Periodic f p) (hp : 0 < p)
    {a b : ℝ} (hab : a ≤ b) {ψ : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc a b)) (hm : MonotoneOn ψ (Icc a b)) (he : ψ b = ψ a + p) :
    eVariationOn (f ∘ ψ) (Icc a b) = eVariationOn f (Icc 0 p) := by
  rw [eVariationOn.comp_eq_of_monotoneOn f ψ hm, hc.image_Icc_of_monotoneOn hab hm,
    he, hf.eVariationOn_period hp]

end Function.Periodic
