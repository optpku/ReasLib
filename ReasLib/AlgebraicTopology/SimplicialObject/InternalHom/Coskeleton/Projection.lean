/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.CostandardSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.CategoryTheory.Limits.Shapes.Products.Reindex
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Costandard powers and coskeleton projections

The costandard `k`-simplex indexes a simplicial power of an object `T`.  In degree `n + 1`,
the unit into the `n`-coskeleton forgets exactly the factors indexed by surjective maps
`[k] ⟶ [n + 1]`.  The target is therefore naturally the power indexed by nonsurjective maps,
and the unit is the corresponding product projection.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.CostandardPower

variable {C : Type u} [Category.{v} C]

/-- The maps indexing degree `q` of the power represented by the costandard `k`-simplex. -/
@[stacks 01GJ "costandard simplex-map indices"]
abbrev Index (k q : ℕ) := ⦋k⦌ ⟶ ⦋q⦌

/-- The boundary indices: simplex maps whose image omits at least one vertex. -/
@[stacks 01GJ "nonsurjective costandard indices"]
abbrev BoundaryIndex (k q : ℕ) :=
  {alpha : Index k q // ¬Function.Surjective alpha.toOrderHom}

/-- The canonical inclusion of boundary indices into all costandard indices. -/
@[stacks 01GJ "boundary-index inclusion"]
def boundaryInclusion (k q : ℕ) : BoundaryIndex k q ↪ Index k q :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- The costandard simplex maps whose canonical image has dimension at most `n`. -/
@[stacks 01GJ "bounded-rank costandard indices"]
abbrev RankIndex (k n : ℕ) (q : SimplexCategory) :=
  { alpha : ⦋k⦌ ⟶ q // (image alpha).len ≤ n }

namespace RankIndex

/-- The canonical image of a bounded-rank index, bundled in the truncated simplex category. -/
@[stacks 01GJ "image simplex of a bounded-rank index"]
def imageObject {k n : ℕ} {q : SimplexCategory} (alpha : RankIndex k n q) :
    SimplexCategory.Truncated n :=
  ⟨image alpha.1, alpha.2⟩

end RankIndex

namespace RankTruncationComparison

end RankTruncationComparison

namespace MatchingHom

end MatchingHom

namespace MatchingInv

end MatchingInv

namespace MatchingIso

end MatchingIso

namespace MatchingIso

end MatchingIso

end CategoryTheory.SimplicialObject.CostandardPower
