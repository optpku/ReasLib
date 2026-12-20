/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.Index
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source-oriented Eilenberg--MacLane extension indices

@stack 0192

The inverse Dold--Kan functor `Γ₀` uses the initial-face (`d₀`) normalization internally.  The
source presentation of the Eilenberg--MacLane extension uses the opposite endpoint of a simplex:
the lower summands are followed by `δ (Fin.last (k + 1))`.  This leaf owns the source-facing
index and partial-pull API by transporting the canonical `Index` API across simplex reversal.
It deliberately does not introduce a second extension object or a transparent alias for `Index`.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.extension

namespace Index

/-- Reverse both epi families in an extension index. -/
@[stacks 0192 "source-oriented reversal of extension indices"]
def rev {k n : ℕ} : Index k n → Index k n
  | .inl a => .inl (SimplexCategory.EpiHom.rev a)
  | .inr a => .inr (SimplexCategory.EpiHom.rev a)

namespace last

/-- The common map represented by a source-oriented extension index.

The lower family uses the final coface, while the upper family is already indexed by
epimorphisms onto `[k + 1]`. -/
@[stacks 0192 "source-oriented Eilenberg-MacLane extension index map"]
def hom {k n : ℕ} : Index k n → (⦋n⦌ ⟶ ⦋k + 1⦌)
  | .inl a => a.hom ≫ SimplexCategory.δ (Fin.last (k + 1))
  | .inr a => a.hom

/-- Pull a source-oriented extension index along a simplex operator.

This is the canonical partial pull transported across `SimplexCategory.rev`; `none` means that
the corresponding summand is sent to zero. -/
@[stacks 0192 "source-oriented partial reindexing of extension summands"]
noncomputable def pull {k m n : ℕ} (a : Index k n)
    (φ : ⦋m⦌ ⟶ ⦋n⦌) : Option (Index k m) :=
  Option.map Index.rev
    (Index.pull (Index.rev a) (SimplexCategory.rev.map φ))

namespace pull

end pull

end last

end Index

end CategoryTheory.SimplicialObject.eilenbergMacLane.extension
