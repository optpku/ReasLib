/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Zichen Wang
-/
import experiment.«optlib-merge».tests.ImageGraphRecovery
import experiment.«optlib-merge».tests.ImageLiminfOperationsRecovery
import experiment.«optlib-merge».tests.ImageLiminfLimitsRecovery
noncomputable section
open Set InnerProductSpace Topology Filter
namespace OptlibRecovery.ImageGraph
open OptlibRecovery.SubgradientView OptlibRecovery.ImageLiminf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x' g' : E} {x g : ℕ → E}

@[simp]
def fx (lscf : LowerSemicontinuous f) (y : E) (nonempty : ∀n, g n ∈ SubderivAt f (x n))
    (x_converge : Tendsto x atTop (𝓝 x')) (g_converge : Tendsto g atTop (𝓝 g')) : real_liminf :=
  comp_real_liminf f lscf x' x x_converge (fx_BddAbove y nonempty x_converge g_converge)

def gy (y : E) (x_converge : Tendsto x atTop (𝓝 x')) (g_converge : Tendsto g atTop (𝓝 g')) :
    real_liminf := tendsto_real_liminf (inner ℝ g' (y-x'))
      (fun n => inner ℝ (g n) (y-x n)) (inequ₃2' y x_converge g_converge)

variable (y : E) (nonempty : ∀n, g n ∈ SubderivAt f (x n)) (lscf : LowerSemicontinuous f)
variable (x_converge : Tendsto x atTop (𝓝 x')) (g_converge : Tendsto g atTop (𝓝 g'))
local notation "F" => fx lscf y nonempty x_converge g_converge
local notation "G" => gy y x_converge g_converge

lemma hax' : (F).x = f ∘ x := rfl

lemma hax : BddAbove (range (F).x) := by
  rw [hax']
  exact fx_BddAbove y nonempty x_converge g_converge

lemma hag' : (G).x = (fun n => inner ℝ (g n) (y-x n)) := rfl

lemma hag : BddAbove (range (G).x) := by
  rw [hag']
  exact (inequ₃2' y x_converge g_converge).bddAbove_range

local notation "hxa" => hax y nonempty lscf x_converge g_converge
local notation "hga" => hag y x_converge g_converge

lemma inequ₂' : lim_inf (const_real_liminf (f y)) ≥
    lim_inf (add_real_liminf F G hxa hga) := by
  rw [lim_inf_eq_filter_liminf, lim_inf_eq_filter_liminf]
  refine Filter.liminf_le_liminf (Eventually.of_forall (inequ₁ y nonempty)) ?_ ?_
  · exact (add_real_liminf F G hxa hga).hx.isBoundedUnder_of_range
  · have hu : BddAbove (range (const_real_liminf (f y)).x) :=
      ⟨f y, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩
    exact hu.isBoundedUnder_of_range.isCoboundedUnder_ge

lemma inequ₂ : f y ≥ lim_inf (add_real_liminf F G hxa hga) := by
  simpa only [liminf_const_eq] using inequ₂' y nonempty lscf x_converge g_converge

lemma inequ₃1 : lim_inf F ≥ f x' :=
  le_liminf_of_lowerSemicontinuous f lscf x' x x_converge
    (fx_BddAbove y nonempty x_converge g_converge)

lemma inequ₃2 : lim_inf G = inner ℝ g' (y-x') :=
  OptlibRecovery.ImageLiminf.liminf_eq _ _ (inequ₃2' y x_converge g_converge)

lemma inequ₃3 : lim_inf F+lim_inf G ≥ f x'+inner ℝ g' (y-x') :=
  add_le_add (inequ₃1 y nonempty lscf x_converge g_converge)
    (inequ₃2 y x_converge g_converge).ge

lemma inequ₃3' : lim_inf G ≥ inner ℝ g' (y-x') :=
  (inequ₃2 y x_converge g_converge).ge

lemma inequ₃''' : lim_inf (add_real_liminf F G hxa hga) ≥ lim_inf F+lim_inf G := by
  rw [lim_inf_eq_filter_liminf, lim_inf_eq_filter_liminf, lim_inf_eq_filter_liminf]
  exact le_liminf_add (F).hx.isBoundedUnder_of_range (hxa).isBoundedUnder_of_range
    (G).hx.isBoundedUnder_of_range (hga).isBoundedUnder_of_range.isCoboundedUnder_ge

lemma inequ₃ : lim_inf (add_real_liminf F G hxa hga) ≥ f x'+inner ℝ g' (y-x') :=
  (inequ₃3 y nonempty lscf x_converge g_converge).trans
    (inequ₃''' y nonempty lscf x_converge g_converge)
end OptlibRecovery.ImageGraph
