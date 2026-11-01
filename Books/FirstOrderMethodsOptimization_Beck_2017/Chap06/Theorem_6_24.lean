module

public import ReasLib.Analysis.Normed.Projection
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Indicator

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

#check (projection_mapping : Set E → E → Set E)

/- Theorem 6.24: a point belongs to the projection set exactly when it belongs to the set
and minimizes the distance from the given point. -/
#check (mem_projection_mapping_iff : ∀ {C : Set E} {x y : E},
  y ∈ P[C] x ↔ y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y)

#check (mem_of_mem_projection_mapping : ∀ {C : Set E} {x y : E},
  y ∈ P[C] x → y ∈ C)

#check (norm_eq_iInf_of_mem_projection_mapping : ∀ {C : Set E} {x y : E},
  y ∈ P[C] x → ‖x - y‖ = ⨅ z : C, ‖x - z‖)

#check (projection_mapping_inter_eq_of_projection_mapping_subset :
  ∀ (C D : Set E) (x : E), (P[C] x).Nonempty → P[C] x ⊆ D →
    P[D ∩ C] x = P[C] x)

section

variable [ProperSpace E]

#check (projection_mapping_nonempty_of_nonempty_isClosed :
  ∀ (C : Set E), C.Nonempty → IsClosed C → ∀ (x : E), (P[C] x).Nonempty)

end

section

variable [InnerProductSpace ℝ E]

#check (eq_of_mem_projection_mapping : ∀ {C : Set E}, Convex ℝ C →
  ∀ {x u v : E}, u ∈ P[C] x → v ∈ P[C] x → u = v)

#check (projection_mapping_subsingleton :
  ∀ (C : Set E), Convex ℝ C → ∀ (x : E), (P[C] x).Subsingleton)

end

/- Theorem 6.24: for a nonempty set, the proximal mapping of its extended indicator
coincides with its set-valued projection mapping. -/
#check (prox_extendedIndicator_eq_projection_mapping :
  ∀ (C : Set E), C.Nonempty → ∀ (x : E), prox[extendedIndicator C] x = P[C] x)

end
