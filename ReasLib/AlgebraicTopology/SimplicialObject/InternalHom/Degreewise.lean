/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Associativity
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Constant.Restriction

/-!
# Degreewise universal property of simplicial internal hom

A representation of the simplicial mapping-object presheaf restricts in degree `n` to the
presheaf represented by maps out of the copower indexed by `U ⊗ Δ[n]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open SSet.stdSimplex
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject

variable {C : Type uC} [Category.{vC} C]

end CategoryTheory.SimplicialObject
