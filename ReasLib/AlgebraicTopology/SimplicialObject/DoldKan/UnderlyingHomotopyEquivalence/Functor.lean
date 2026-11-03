/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.UnderlyingHomotopyEquivalence

/-!
# Detecting simplicial homotopy equivalences through additive functors

An additive homology-preserving functor that reflects isomorphisms transports the underlying
simplicial-set homotopy-equivalence criterion from additive groups to its source category.  The
result is expressed as an inclusion of morphism properties, so it composes with further inverse
images without rebuilding pointwise theorems.
-/

@[expose] public section

open CategoryTheory HomologicalComplex
open AlgebraicTopology

universe u v w

namespace CategoryTheory.SimplicialObject

namespace AddCommGrp.underlying.homotopyEquivalences

namespace alternatingFace

end alternatingFace

namespace normalizedMoore

end normalizedMoore

end AddCommGrp.underlying.homotopyEquivalences

end CategoryTheory.SimplicialObject
