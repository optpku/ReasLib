/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.BlockSum
public import ReasLib.Analysis.Convex.Conjugate.DomainSupport

/-!
# Recession of conjugates of block sums

For a sum of proper convex functions on independent coordinate blocks, the
recession function of the Fenchel conjugate is the sum of the recession functions
of the individual conjugates evaluated on the corresponding dual blocks. This
follows by computing the support function of the effective domain blockwise.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

open EuclideanSpace
open scoped BigOperators

/-- Recession of the block-sum conjugate splits by blocks at an unblocked covector. -/
lemma recession_conjugate_blockSum {n m : Nat}
    (f : Fin m → (Fin n → ℝ) → EReal) (xStar : Fin m → Fin n → ℝ)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i)) :
    let g : (Fin (m * n) → ℝ) → EReal :=
      fun x => ∑ i, f i (blockProjCoord (n := n) (m := m) i x)
    recessionFunctionEReal (fenchelConjugate g) (unblock (n := n) (m := m) xStar) =
      ∑ i : Fin m, recessionFunctionEReal (fenchelConjugate (f i)) (xStar i) := by
  intro g
  have hg : ProperConvexFunctionOn Set.univ g := properConvexFunctionOn_blockSum f hf
  have hsupport := support_domain_blockSum (n := n) (m := m) f xStar
    (fun i x => (hf i).2.2 x (Set.mem_univ x))
  change SupportFunction.coordinate (effectiveDomain Set.univ g) (unblock xStar) = _ at hsupport
  simpa only [effectiveDomain_univ_eq_effective_domain,
    support_domain_eq_recession_conjugate g hg,
    fun i => support_domain_eq_recession_conjugate (f i) (hf i)] using hsupport

end ERealConvex
