import experiment.«optlib-merge».tests.ProxExistenceRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.ProxFinal
open OptlibRecovery.ProxViews
variable {E:Type*} [NormedAddCommGroup E]

def prox_point (f : E → ℝ) (x : E) (h : ∃ y, prox_set f x y) : E :=
  Classical.choose h

theorem prox_point_mem_prox (f:E→ℝ) (x:E) (h:∃y,prox_set f x y) :
    prox_point f x h∈prox[f.toEReal] x :=
  (prox_prop_iff f x _).mp (Classical.choose_spec h)

section CompleteProper
variable [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]

def prox_point_c (f : E → ℝ) (x : E) (hc : LowerSemicontinuous f)
    (lbdf : BddBelow (f '' univ)) : E :=
  have h : ∃ y, prox_set f x y := by
    apply prox_well_define f hc lbdf x
  Classical.choose h

def prox_point_c' (f : E → ℝ) (x : E) (hc : ContinuousOn f univ)
    (hconv : ConvexOn ℝ univ f) : E :=
  have h : ∃ y, prox_set f x y := by
    apply prox_well_define_convex f hc hconv x
  Classical.choose h

theorem prox_point_c_mem_prox (f:E→ℝ) (x:E) (hc:LowerSemicontinuous f)
    (hb:BddBelow (f '' univ)) : prox_point_c f x hc hb∈prox[f.toEReal] x :=
  (prox_prop_iff f x _).mp (Classical.choose_spec (prox_well_define f hc hb x))

theorem prox_point_c'_mem_prox (f:E→ℝ) (x:E) (hc:ContinuousOn f univ)
    (hf:ConvexOn ℝ univ f) : prox_point_c' f x hc hf∈prox[f.toEReal] x :=
  (prox_prop_iff f x _).mp (Classical.choose_spec (prox_well_define_convex f hc hf x))
end CompleteProper
end OptlibRecovery.ProxFinal
