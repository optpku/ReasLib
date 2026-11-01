module

public import ReasLib.Analysis.Convex.SeparableSum
public import Mathlib.Analysis.Calculus.FDeriv.Defs

@[expose] public section

universe u

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, NormedSpace ℝ (Ei i)]

/-- A block-separable composite model has proper, lower semicontinuous, convex block terms
continuous on their effective domains. Its smooth term avoids bottom, is lower semicontinuous
with convex effective domain, and has a real-valued restriction differentiable on the interior
of that domain. The effective domain of the separable sum lies in that interior. -/
class IsAlternatingMinimizationCompositeModel
    (f : ((i : Fin p) → Ei i) → EReal)
    (g : (i : Fin p) → Ei i → EReal) : Prop where
  g_proper (i : Fin p) : IsProperExtendedRealFunction (g i)
  g_closed (i : Fin p) : LowerSemicontinuous (g i)
  g_convex (i : Fin p) : is_convex_function (g i)
  g_continuousOn_effective_domain (i : Fin p) :
    ContinuousOn (g i) (effective_domain (g i))
  f_ne_bot (x : (i : Fin p) → Ei i) : f x ≠ ⊥
  f_closed : LowerSemicontinuous f
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  f_toReal_differentiableOn_interior_effective_domain :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f))
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain (separableSum g) ⊆ interior (effective_domain f)

namespace IsAlternatingMinimizationCompositeModel

variable {f : ((i : Fin p) → Ei i) → EReal}
variable {g : (i : Fin p) → Ei i → EReal}

/-- The blockwise properness assumptions and the domain-compatibility clause force
`effective_domain f` to be nonempty. -/
theorem f_effective_domain_nonempty
    (h : IsAlternatingMinimizationCompositeModel f g) :
    (effective_domain f).Nonempty := by
  rcases (separableSum_proper g h.g_proper).effective_domain_nonempty with ⟨x, hx⟩
  exact ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩

/-- The smooth term of a block-separable composite model is proper. -/
theorem f_proper
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f where
  ne_bot := h.f_ne_bot
  effective_domain_nonempty := h.f_effective_domain_nonempty

/-- A block-separable composite model induces properness of its smooth term. -/
instance instIsProperExtendedRealFunction
    (h : IsAlternatingMinimizationCompositeModel f g) :
    IsProperExtendedRealFunction f :=
  h.f_proper

end IsAlternatingMinimizationCompositeModel

end
