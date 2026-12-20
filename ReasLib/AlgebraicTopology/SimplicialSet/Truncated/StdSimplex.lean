/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Standard simplices in a truncated simplex category

When `k ≤ n`, restricting the standard simplex `Δ[k]` to degrees at most `n` gives the
representable presheaf of the bundled truncated simplex `⦋k, hk⦌ₙ`. This file exposes that
identification and its Yoneda equivalence.
-/

@[expose] public section

open CategoryTheory Opposite
open SimplexCategory Truncated
open SSet.stdSimplex
open scoped Simplicial SimplexCategory.Truncated

universe u

namespace SSet.Truncated

/-- The morphism from the top truncated simplex determined by a simplex of a restricted standard
simplex. -/
@[stacks 017F "truncated standard simplex classification map"]
def stdSimplex.simplexMap {n k : ℕ} (hk : k ≤ n)
    (Δ : (SimplexCategory.Truncated n)ᵒᵖ)
    (u : ((SSet.truncation n).obj (Δ[k] : SSet.{u})).obj Δ) :
    op ⦋k,hk⦌ₙ ⟶ Δ :=
  (SimplexCategory.Truncated.Hom.tr (SSet.stdSimplex.objEquiv u) (unop Δ).property hk).op

namespace stdSimplex.simplexMap

end stdSimplex.simplexMap

/-- Send a simplex of the restricted standard simplex to its truncated representable map. -/
@[stacks 017F "truncated standard simplex object-equivalence map"]
def stdSimplex.objEquiv.forward {n k : ℕ} (hk : k ≤ n)
    {Δ : SimplexCategory.Truncated n}
    (x : ((SSet.truncation n).obj (Δ[k] : SSet.{u})).obj (op Δ)) :
    (uliftYoneda.{u}.obj ⦋k,hk⦌ₙ).obj (op Δ) :=
  ⟨ObjectProperty.homMk (SSet.stdSimplex.objEquiv x)⟩

/-- Recover a restricted standard-simplex simplex from its truncated representable map. -/
@[stacks 017F "truncated standard simplex object-equivalence inverse"]
def stdSimplex.objEquiv.inverse {n k : ℕ} (hk : k ≤ n)
    {Δ : SimplexCategory.Truncated n}
    (f : (uliftYoneda.{u}.obj ⦋k,hk⦌ₙ).obj (op Δ)) :
    ((SSet.truncation n).obj (Δ[k] : SSet.{u})).obj (op Δ) :=
  SSet.stdSimplex.objEquiv.symm f.down.hom

namespace stdSimplex.iso

end stdSimplex.iso

end SSet.Truncated
