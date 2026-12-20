/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Concave.Biconjugate

/-!
# Sign changes and closure in Fenchel conjugation

Negating the concave conjugate gives the convex Fenchel conjugate of the
negated function evaluated at the opposite covector. For a convex extended-real
function, biconjugation also identifies the closure defined by epigraph closure
with the closure defined by affine minorants.
-/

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
