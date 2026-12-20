/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic

/-!
# The Kurdyka–Łojasiewicz inequality at a point

`HasKLAt` expresses a local inequality for a real-valued objective and a
supplied extended nonnegative slope. In a strict upper level band, the
derivative of a desingularizing function at the objective gap times the
slope is at least one.

`HasKLAtEReal` formulates the same bound for finite values of an extended-real
objective near a finite-valued base point. The module shows that the two
formulations agree under coercion and gives conditions for transferring the
extended-real bound to a real representative on the relevant level band.
-/

public section
open Set Filter Topology
/-- Kurdyka-Lojasiewicz inequality for a scalar objective and an extended-real slope.
The topological statement is independent of a particular subdifferential representation. -/
@[expose] def HasKLAt {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (slope : X → ENNReal) (x : X) : Prop :=
  ∃ η ∈ Ioi 0, ∃ s ∈ 𝓝 x, ∃ φ, IsKLDesingularizer φ η ∧
    ∀ y ∈ s ∩ {y | f x < f y ∧ f y < f x+η},
      1 ≤ ENNReal.ofReal (deriv φ (f y-f x))*slope y

/-- KL inequality for an extended-real objective at a finite-valued point.
The slope is an externally supplied ENNReal-valued function.
Only finite values in a strict upper level band enter the inequality; no arithmetic
on infinite objective values, or real-valued extension of the objective, is used. -/
@[expose] def HasKLAtEReal {X : Type*} [TopologicalSpace X]
    (F : X → EReal) (slope : X → ENNReal) (x : X) : Prop :=
  ∃ a : ℝ, F x = (a:EReal) ∧ ∃ η ∈ Ioi 0, ∃ s ∈ 𝓝 x, ∃ φ,
    IsKLDesingularizer φ η ∧ ∀ y ∈ s, ∀ b : ℝ, F y = (b:EReal) →
      a < b ∧ b < a+η →
        1 ≤ ENNReal.ofReal (deriv φ (b-a))*slope y

/-- For finite real objectives, the EReal KL condition agrees exactly with the
existing scalar KL interface. -/
theorem hasKLAtEReal_coe_iff {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {slope : X → ENNReal} {x : X} :
    HasKLAtEReal (fun y => (f y:EReal)) slope x ↔ HasKLAt f slope x := by
  constructor
  · rintro ⟨a,ha,η,hη,s,hs,φ,hφ,hineq⟩
    have ha' : a = f x := (EReal.coe_injective ha).symm
    subst a
    refine ⟨η,hη,s,hs,φ,hφ,?_⟩
    intro y hy
    exact hineq y hy.1 (f y) rfl hy.2
  · rintro ⟨η,hη,s,hs,φ,hφ,hineq⟩
    refine ⟨f x,rfl,η,hη,s,hs,φ,hφ,?_⟩
    intro y hy b hb hband
    have hb' : b = f y := (EReal.coe_injective hb).symm
    subst b
    exact hineq y ⟨hy,hband⟩

/-- Finite-band value transport turns an EReal KL inequality into the scalar KL
interface. The supplied real function preserves finite values, and every value
strictly above the base represents a finite objective value. No regularity or
subdifferential identity for that auxiliary function is assumed. -/
theorem HasKLAtEReal.hasKLAt_of_finite_band {X : Type*} [TopologicalSpace X]
    {F : X → EReal} {slope : X → ENNReal} {x : X} {R : X → ℝ} {a : ℝ}
    (h : HasKLAtEReal F slope x) (hx : F x = (a:EReal))
    (hR : ∀ y (b : ℝ), F y = (b:EReal) → R y = b)
    (hfinite : ∀ y, a < R y → F y = (R y:EReal)) : HasKLAt R slope x := by
  obtain ⟨b,hb,η,hη,s,hs,φ,hφ,hineq⟩ := h
  have hb' : b = a := EReal.coe_injective (hb.symm.trans hx)
  have hxval : R x = b := hR x b hb
  refine ⟨η,hη,s,hs,φ,hφ,?_⟩
  intro y hy
  have hgt : a < R y := by rw [←hb',←hxval];exact hy.2.1
  have hh := hineq y hy.1 (R y) (hfinite y hgt)
    (by simpa only [hxval] using! hy.2)
  simpa only [hxval] using! hh
