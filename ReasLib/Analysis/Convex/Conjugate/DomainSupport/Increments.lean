module

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport

@[expose] public section

namespace ERealConvex

/-- The support of the conjugate domain of a proper closed convex function is the supremum
of its increments in the given direction over the primal effective domain. -/
theorem support_domain_conjugate_eq_iSup_increment {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (hclosed : ERealFunction.ClosedConvexFunction f)
    (w : Fin n → ℝ) :
    SupportFunction.coordinate (effective_domain (fenchelConjugate f)) w =
      ⨆ v : effective_domain f, f (v.1 + w) - f v.1 := by
  rw [support_domain_conjugate_eq_recession f hf hclosed, recessionFunctionEReal, ← sSup_range]
  congr 1
  ext r
  exact ⟨fun ⟨v, hv, hr⟩ ↦ ⟨⟨v, hv⟩, hr.symm⟩,
    fun ⟨v, hr⟩ ↦ ⟨v.1, v.2, hr.symm⟩⟩

end ERealConvex
