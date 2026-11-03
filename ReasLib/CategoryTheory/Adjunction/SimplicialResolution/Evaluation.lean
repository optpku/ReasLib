/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Contraction

/-!
# Evaluating contracted adjunction resolutions

This leaf evaluates both functor-level contractions at objects. It retains the concrete
pointwise extra degeneracies, inverses, homotopies, and bundled homotopy equivalences rather
than exposing only the final property. The uncontracted evaluation functors live in
`Construction`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open Opposite
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe uA uS vA vS

namespace CategoryTheory.Adjunction.SimplicialResolution

variable {A : Type uA} {S : Type uS} [Category.{vA} A] [Category.{vS} S]
variable {U : S ⥤ A} {V : A ⥤ S}

end CategoryTheory.Adjunction.SimplicialResolution
