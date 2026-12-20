/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Almost-everywhere predicates for Giry join and bind

Almost-everywhere laws for measure join and bind used to compute conditional expectations.
-/

open Filter

namespace MeasureTheory.Measure

variable {α β : Type*}
variable [MeasurableSpace α] [MeasurableSpace β]

/-- A measurable predicate that holds almost everywhere under almost every component measure
also holds almost everywhere under the joined measure. -/
lemma ae_join_of_ae_ae
  {m : Measure (Measure α)}
  {p : α → Prop} (hp : MeasurableSet {a | p a})
  (h : ∀ᵐ μ ∂ m, ∀ᵐ a ∂ μ, p a) :
  ∀ᵐ a ∂ m.join, p a := by
  apply ae_iff.mpr
  rw [join_apply]
  have := lintegral_zero (μ := m)
  apply Eq.symm
  apply this.symm.trans
  apply lintegral_congr_ae
  apply Eventually.mono h
  intro μ hμ
  simp
  apply Eq.symm
  apply ae_iff.mp
  exact hμ
  apply MeasurableSet.compl hp

/-- For a family of measures that is almost everywhere measurable with respect to the outer
measure, a measurable predicate that holds almost everywhere under almost every component
measure also holds almost everywhere under the bound measure. -/
lemma ae_bind_of_ae_ae
  {m : Measure α}
  {p : β → Prop} (hp : MeasurableSet {a | p a})
  {f : α → Measure β}
  (hf : AEMeasurable f m)
  (h  : ∀ᵐ a ∂ m, ∀ᵐ b ∂ f a, p b) :
  ∀ᵐ b ∂ m.bind f, p b := by
  unfold Measure.bind
  apply ae_join_of_ae_ae hp
  refine (ae_map_iff hf ?_).2 h
  have evalMeasurable : Measurable (fun ν : Measure β => ν {b | ¬ p b}) :=
    Measure.measurable_coe hp.compl
  have measurableZero : MeasurableSet ((fun ν : Measure β => ν {b | ¬ p b}) ⁻¹' {0}) :=
    evalMeasurable (measurableSet_singleton 0)
  convert measurableZero using 1
  ext ν
  exact ae_iff


end MeasureTheory.Measure
