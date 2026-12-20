/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Constant
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialSet.Truncated.SkeletonULift
public import ReasLib.CategoryTheory.Functor.IndexedCoproduct.ConstHom
public import Mathlib.CategoryTheory.CommSq

/-!
# Coskeletons and simplicial internal homs

Restriction to the first `n` simplicial degrees converts maps into an objectwise `n`-coskeleton
from a constant copower indexed by `K` into maps from the copower indexed by `sk n K`.  This
equivalence is natural in the constant object, hence packages as an isomorphism of presheaves.
When `K = Δ[q]`, standard-simplex evaluation says that degree `q` of the coskeleton represents
the corresponding constant-object mapping presheaf.

The arbitrary-index copower equivalence is the root API.  The degreewise representability and
the comparison with degree zero of an internal mapping object are its representable-simplex
specializations.  None of these declarations requires coskeletons for unrelated truncated
simplicial objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SSet.stdSimplex
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.internalHom.coskeleton

variable {C : Type u} [Category.{v} C]

namespace rightKan

section ConstantRestriction

variable (n : ℕ) (K : SSet.{w}) (V : SimplicialObject C) {W : SimplicialObject C}
variable (ε : (SimplexCategory.Truncated.inclusion n).op ⋙ W ⟶ (truncation n).obj V)
variable [W.IsRightKanExtension ε]
variable [HasConstCopowers K C]
variable [HasConstCopowers ((SSet.sk n).obj K) C]

end ConstantRestriction

end rightKan

section ConstantRestriction

variable (n : ℕ) (K : SSet.{w}) (V : SimplicialObject C)
variable [HasConstCopowers K C]
variable [HasConstCopowers ((SSet.sk n).obj K) C]
variable [((truncation n).obj V).HasCoskeleton]

end ConstantRestriction

namespace degree

section Representation

variable (n q : ℕ) (V : SimplicialObject C)
variable [HasConstCopowers (Δ[q] : SSet.{w}) C]
variable [HasConstCopowers ((SSet.sk n).obj (Δ[q] : SSet.{w})) C]
variable [((truncation n).obj V).HasCoskeleton]

end Representation

namespace zero

section Comparison

variable (n q : ℕ) (V : SimplicialObject C)
variable [HasConstCopowers (Δ[q] : SSet.{w}) C]
variable [HasCopowers ((SSet.sk n).obj (Δ[q] : SSet.{w})) C]
variable [((truncation n).obj V).HasCoskeleton]

end Comparison

end zero

end degree

end CategoryTheory.SimplicialObject.internalHom.coskeleton

namespace CategoryTheory.SimplicialObject.internalHom.deltaOne

variable {C : Type u} [Category.{v} C]
variable (T : SimplicialObject C)
variable [HasCopowers (Δ[0] : SSet.{w}) C]
variable [HasCopowers (Δ[1] : SSet.{w}) C]
variable [HasInternalHom (Δ[0] : SSet.{w}) T]
variable [HasInternalHom (Δ[1] : SSet.{w}) T]
variable [HasBinaryProduct (internalHom (Δ[0] : SSet.{w}) T)
  (internalHom (Δ[0] : SSet.{w}) T)]

/-- The endpoint-pair morphism from the internal mapping object out of the simplicial interval
to the product of the two internal mapping objects out of a point. -/
@[stacks 01GQ "endpoint pair on the simplicial internal hom"]
def endpointPair :
    internalHom (Δ[1] : SSet.{w}) T ⟶
      internalHom (Δ[0] : SSet.{w}) T ⨯ internalHom (Δ[0] : SSet.{w}) T :=
  prod.lift
    (precomp (SSet.stdSimplex.δ (1 : Fin 2)) T)
    (precomp (SSet.stdSimplex.δ (0 : Fin 2)) T)

namespace endpointPair

end endpointPair

end CategoryTheory.SimplicialObject.internalHom.deltaOne
