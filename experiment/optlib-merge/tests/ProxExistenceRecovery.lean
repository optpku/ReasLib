import ReasLib.Optimization.Proximal.Real.Existence
import experiment.«optlib-merge».tests.ProxViewsDataRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.ProxFinal
open OptlibRecovery.ProxViews
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]

theorem prox_set_compact_of_lowersemi (f : E → ℝ) (hc : LowerSemicontinuous f)
    (lbdf : BddBelow (f '' univ)) :
    ∀ x, Nonempty (prox_set f x) ∧ IsCompact (prox_set f x) := by
  intro x
  have hb : BddBelow (Set.range f) := by simpa only [Set.image_univ] using lbdf
  obtain ⟨⟨y,hy⟩,hcpt⟩ := prox_toEReal_nonempty_isCompact_of_lowerSemicontinuous_bddBelow hc hb x
  rw [prox_set_eq]
  exact ⟨⟨⟨y,hy⟩⟩,hcpt⟩

theorem prox_set_compact_of_convex (f : E → ℝ) (hc : ContinuousOn f univ)
    (hconv : ConvexOn ℝ univ f) :
    ∀ x, Nonempty (prox_set f x) ∧ IsCompact (prox_set f x) := by
  intro x
  obtain ⟨y,hy⟩ := prox_eq_singleton_of_proper_closed_convex f.toEReal
    (Function.toEReal_isProper f)
    (continuous_real_isClosed (continuousOn_univ.mp hc))
    (Function.toEReal_isConvexFunction hconv) x
  rw [prox_set_eq,hy]
  exact ⟨⟨⟨y,Set.mem_singleton y⟩⟩,isCompact_singleton⟩

theorem prox_well_define (f : E → ℝ) (hc : LowerSemicontinuous f) (lbdf : BddBelow (f '' univ)) :
    ∀ x, ∃ y, prox_prop f x y := by
  intro x
  obtain ⟨⟨y,hy⟩⟩ := (prox_set_compact_of_lowersemi f hc lbdf x).1
  exact ⟨y,hy⟩

theorem prox_well_define_convex (f : E → ℝ) (hc : ContinuousOn f univ)
    (hconv : ConvexOn ℝ univ f) :
  ∀ x, ∃ y, prox_prop f x y := by
  intro x
  obtain ⟨⟨y,hy⟩⟩ := (prox_set_compact_of_convex f hc hconv x).1
  exact ⟨y,hy⟩

end OptlibRecovery.ProxFinal
