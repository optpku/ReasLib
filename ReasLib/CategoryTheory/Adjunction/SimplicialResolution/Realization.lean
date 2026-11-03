/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Contraction

/-!
@stack 08ND

# Contracting arbitrary realizations of adjunction resolutions

Any realization of the iterated comonad formulas is canonically isomorphic to the standard
augmented resolution. This leaf transports both endpoint contractions across that comparison
and retains the resulting concrete inverses and bundled homotopy equivalences.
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
