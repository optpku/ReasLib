/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport

/-!
# The support of a conjugate domain via increments

For a proper closed convex function on `Fin n → ℝ`, the support function of the effective
domain of its Fenchel conjugate in a direction `w` is the supremum of the increments
`f (v + w) - f v` over base points `v` in the effective domain of `f`. The formula
expresses the support function as the recession function of `f`.
-/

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
