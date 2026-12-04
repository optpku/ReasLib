module

public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate

public section

namespace ERealConvex

/-- Negating the concave conjugate gives the Fenchel conjugate of the negative
function evaluated at the opposite vector. -/
theorem neg_concaveConjugate_eq_fenchel_comp_neg {n : ℕ} (g : (Fin n → ℝ) → EReal) :
    (fun p => -(concaveConjugate g p)) = fun p => fenchelConjugate (fun z => -g z) (-p) := by
  funext p
  rw [concaveConjugate_eq_neg_fenchelConjugate, neg_neg]

/-- The graph closure and the affine-minorant closure of a convex extended-real
function coincide. -/
theorem convexFunctionClosure_eq_clConv {n : ℕ} {f : (Fin n → ℝ) → EReal} (hf : ConvexFunction f) :
    convexFunctionClosure f = clConv n f :=
  (biconjugate_eq_convexFunctionClosure hf).symm.trans
    (fenchelConjugate_biconjugate_eq_clConv (n := n) (f := f))

end ERealConvex
