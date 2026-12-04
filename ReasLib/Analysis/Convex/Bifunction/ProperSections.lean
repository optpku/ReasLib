module

public import Mathlib.Analysis.Convex.Basic
public import ReasLib.Analysis.Convex.ProperFunction

@[expose] public section

namespace Bifunction

variable {U X : Type*}

/-- The parameter domain is the projection of the effective domain of the uncurried function. -/
theorem parameterDomain_eq_fst_image (F : U → X → EReal) :
    {u | (effective_domain (F u)).Nonempty} = Prod.fst '' effective_domain (Function.uncurry F) := by
  ext u
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(u, x), hx, rfl⟩
  · rintro ⟨⟨u, x⟩, hx, rfl⟩
    exact ⟨x, hx⟩

/-- If the joint domain is convex, so is its projection onto the parameter space. -/
theorem convex_parameterDomain [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]
    {F : U → X → EReal} (h : Convex ℝ (effective_domain (Function.uncurry F))) :
    Convex ℝ {u | (effective_domain (F u)).Nonempty} := by
  rw [parameterDomain_eq_fst_image]
  exact h.linear_image (LinearMap.fst ℝ U X)

/-- When a section avoids negative infinity, membership in the parameter domain is
equivalent to properness of that section. -/
theorem mem_parameterDomain_iff_proper {F : U → X → EReal} {u : U}
    (h : ∀ x, F u x ≠ ⊥) : (effective_domain (F u)).Nonempty ↔ IsProperExtendedRealFunction (F u) :=
  ⟨fun hx => ⟨h, hx⟩, fun hf => hf.effective_domain_nonempty⟩

end Bifunction
