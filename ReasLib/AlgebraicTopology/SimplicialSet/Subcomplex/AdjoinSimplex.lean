/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.MissingSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
@stack 018R

# Adjoining one simplex to a simplicial subset

This file packages the canonical boundary map associated to a missing nondegenerate simplex and
the resulting pushout criterion. The construction is owned by the missing-simplex datum
`SSet.Subcomplex.N`, independently of any chapter-level filtration argument.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace SSet.Subcomplex.N

variable {V : SSet.{u}} {U : V.Subcomplex} (x : U.N)

/-- The canonical map from the boundary of a missing simplex to the old subcomplex. -/
@[stacks 018R "boundary map for a simplex attachment"]
def boundaryMap (hboundary : x.boundaryRangeLE) : ∂Δ[x.dim].toSSet ⟶ U.toSSet :=
  U.lift (∂Δ[x.dim].ι ≫ yonedaEquiv.symm x.simplex) hboundary

end SSet.Subcomplex.N

namespace SSet.Subcomplex.singleSimplex

variable {V : SSet.{u}} {U W : V.Subcomplex}

/-- Lemma 14.21.7 (018R): the degreewise conditions saying that `V` is obtained from `U` by
adjoining the simplex `x` in degree `n`, with every higher missing simplex degenerate. -/
@[stacks 018R "degreewise conditions for adjoining one simplex"]
structure Degreewise (U : V.Subcomplex) (n : ℕ) (x : V _⦋n⦌) : Prop where
  /-- The simplex being adjoined does not already belong to the subcomplex. -/
  notMem : x ∉ U.obj _
  /-- Below degree `n`, the subcomplex already contains every simplex. -/
  eq_top_of_lt : ∀ i, i < n → U.obj (op ⦋i⦌) = Set.univ
  /-- In degree `n`, adjoining `x` exhausts all simplices. -/
  obj_union_singleton : U.obj (op ⦋n⦌) ∪ {x} = Set.univ
  /-- Above degree `n`, every simplex outside the subcomplex is degenerate. -/
  degenerate_of_lt : ∀ {j}, n < j → ∀ z : V _⦋j⦌,
    z ∉ U.obj _ → z ∈ V.degenerate j

namespace Degreewise

end Degreewise

/-- A single-simplex attachment from `U` to `W`, retaining the missing nondegenerate simplex,
its boundary condition, and the resulting join equality as reusable data. -/
@[stacks 018S "single-simplex attachment"]
structure Attachment (U W : V.Subcomplex) where
  /-- The nondegenerate simplex missing from the source subcomplex. -/
  simplex : U.N
  /-- The boundary of the attached simplex already lies in the source subcomplex. -/
  boundary : simplex.boundaryRangeLE
  /-- Adjoining the simplex to the source gives the target subcomplex. -/
  adjoin_eq : U ⊔ Subcomplex.ofSimplex simplex.simplex = W

namespace Attachment

/-- Build an attachment from a specified missing simplex, its boundary condition, and the
equality identifying the target with the resulting join. -/
@[stacks 018S "attachment from a missing simplex"]
def ofSimplex (x : U.N) (boundary : x.boundaryRangeLE)
    (adjoin_eq : U ⊔ Subcomplex.ofSimplex x.simplex = W) : Attachment U W where
  simplex := x
  boundary := boundary
  adjoin_eq := adjoin_eq

/-- The canonical attachment obtained by adjoining a specified missing simplex. -/
@[stacks 018S "canonical attachment adjoining a missing simplex"]
def adjoin (x : U.N) (boundary : x.boundaryRangeLE) :
    Attachment U (U ⊔ Subcomplex.ofSimplex x.simplex) :=
  ofSimplex x boundary rfl

/-- The canonical boundary map of a single-simplex attachment. -/
@[stacks 018S "boundary map of a single-simplex attachment"]
def boundaryMap (A : Attachment U W) :
    ∂Δ[A.simplex.dim].toSSet ⟶ U.toSSet :=
  A.simplex.boundaryMap A.boundary

/-- The canonical inclusion of the source into the target of an attachment. -/
@[stacks 018S "source map of a single-simplex attachment"]
def sourceMap (A : Attachment U W) : U.toSSet ⟶ W.toSSet :=
  Subcomplex.homOfLE (le_sup_left.trans A.adjoin_eq.le)

/-- The canonical simplex map into the target of an attachment. -/
@[stacks 018S "simplex map of a single-simplex attachment"]
def simplexMap (A : Attachment U W) : Δ[A.simplex.dim] ⟶ W.toSSet :=
  Subcomplex.toOfSimplex A.simplex.simplex ≫
    Subcomplex.homOfLE (le_sup_right.trans A.adjoin_eq.le)

end Attachment

namespace Degreewise

end Degreewise

end SSet.Subcomplex.singleSimplex
