/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Zichen Wang
-/
import experiment.«optlib-merge».tests.ImageLiminfRecovery
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Semicontinuity.Basic
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.ImageLiminf
section
variable {E : Type*} [NormedAddCommGroup E]
variable (f : E → ℝ) (lscf : LowerSemicontinuous f) (x' : E)
variable (x : ℕ → E) (x_converge : Tendsto x atTop (𝓝 x'))
variable (hfa : BddAbove (range (f ∘ x)))

lemma point_eventually {b : ℝ} {φ : ℕ → E}
    (h : ∀ᶠa in 𝓝 x', f a > b) (hφ : Tendsto φ atTop (𝓝 x')) :
    ∀ᶠn in atTop, f (φ n) > b := hφ.eventually h

lemma point_tendsto {b : ℝ} (x_converge : Tendsto x atTop (𝓝 x'))
    (h : ∀ᶠa in 𝓝 x', f a > b) : ∀ᶠa : ℕ in atTop, (f ∘ x) a ≥ b :=
  (point_eventually f x' h x_converge).mono (fun _ hb => hb.le)

lemma f_IsBoundedUnder (lscf : LowerSemicontinuous f) (x' : E)
    (x : ℕ → E) (x_converge : Tendsto x atTop (𝓝 x')) :
    IsBoundedUnder (fun a b => a ≥ b) atTop (f ∘ x) := by
  apply isBoundedUnder_of_eventually_ge (a := f x'-1)
  exact point_tendsto f x' x x_converge (lscf x' (f x'-1) (sub_lt_self _ zero_lt_one))

def comp_real_liminf : real_liminf :=
  bounded_liminf (IsBoundedUnder.bddBelow_range $
    f_IsBoundedUnder f lscf x' x x_converge) hfa

lemma comp_point_tendsto_eq (φ : ℕ → ℕ) (n : ℕ) :
    ((comp_real_liminf f lscf x' x x_converge hfa).x ∘ φ) n = f ((x ∘ φ) n) := rfl

lemma comp_point_tendsto {b : ℝ} {φ : ℕ → ℕ}
    (h : ∀ᶠa in 𝓝 x', f a > b) (hφ : StrictMono φ) :
    ∀ᶠa : ℕ in atTop, ((comp_real_liminf f lscf x' x x_converge hfa).x ∘ φ) a > b :=
  (x_converge.comp hφ.tendsto_atTop).eventually h

lemma le_liminf_of_lowerSemicontinuous :
    lim_inf (comp_real_liminf f lscf x' x x_converge hfa) ≥ f x' := by
  rw [lim_inf_eq_filter_liminf]
  change f x' ≤ Filter.liminf (f ∘ x) atTop
  apply (Filter.le_liminf_iff hfa.isBoundedUnder_of_range.isCoboundedUnder_ge
    (f_IsBoundedUnder f lscf x' x x_converge)).mpr
  intro b hb
  exact x_converge.eventually (lscf x' b hb)
end

section
variable (x' : ℝ) (f : ℕ → ℝ)
lemma f_converge_BddBelow (x_converge : Tendsto f atTop (𝓝 x')) :
    BddBelow (range f) := Tendsto.bddBelow_range x_converge

lemma f_converge_BddAbove (x_converge : Tendsto f atTop (𝓝 x')) :
    BddAbove (range f) := Tendsto.bddAbove_range x_converge

def tendsto_real_liminf (x_converge : Tendsto f atTop (𝓝 x')) : real_liminf where
  x := f
  hx := f_converge_BddBelow x' f x_converge
  hxα := BddAbove_inf_BddAbove (f_converge_BddBelow x' f x_converge)
    (Tendsto.bddAbove_range x_converge)

lemma liminf_eq (x_converge : Tendsto f atTop (𝓝 x')) :
    lim_inf (tendsto_real_liminf x' f x_converge) = x' := by
  rw [lim_inf_eq_filter_liminf]
  exact x_converge.liminf_eq
end

section
variable (x : ℝ)
def fx : ℕ → ℝ := fun _ => x

lemma tendsto_cosnt_real_liminf : Tendsto (fx x) atTop (𝓝 x) := tendsto_const_nhds

def const_real_liminf : real_liminf :=
  tendsto_real_liminf x (fx x) (tendsto_cosnt_real_liminf x)

lemma liminf_const_eq : lim_inf (const_real_liminf x) = x := by
  rw [lim_inf_eq_filter_liminf]
  exact Filter.liminf_const (f := (atTop : Filter ℕ)) x
end
end OptlibRecovery.ImageLiminf
