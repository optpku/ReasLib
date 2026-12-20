/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.DoldKan.Normalized
public import Mathlib.Algebra.Homology.QuasiIso
public import ReasLib.AlgebraicTopology.SimplicialObject.Underlying.HomotopyEquivalence
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
@stack 08P2

# Underlying homotopy equivalences of simplicial abelian groups

For simplicial abelian groups, a homotopy equivalence after forgetting to simplicial sets induces
quasi-isomorphisms on both the alternating-face and normalized Moore complexes. This is stronger
than preservation of additive simplicial homotopy equivalences: the chosen underlying homotopies
need not be additive.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open AlgebraicTopology

universe u

namespace CategoryTheory.SimplicialObject

namespace AddCommGrp

namespace underlying

/-- The specialization to additive commutative groups of the general morphism property detected
by an underlying functor to types. -/
@[stacks 08P2 "underlying homotopy equivalences of simplicial abelian groups"]
abbrev homotopyEquivalences :
    MorphismProperty (SimplicialObject AddCommGrpCat.{u}) :=
  Underlying.homotopyEquivalences (forget AddCommGrpCat)

namespace homotopyEquivalences

namespace alternatingFace

end alternatingFace

namespace normalizedMoore

end normalizedMoore
end homotopyEquivalences

end underlying

end AddCommGrp

end CategoryTheory.SimplicialObject
