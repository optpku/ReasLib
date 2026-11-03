/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Construction
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy.Homotopy
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.ExtraDegeneracy

/-!
# Contracting simplicial resolutions from adjunctions

The triangle identities provide canonical sections after composing an adjunction resolution
with either adjoint. This leaf packages the two endpoint conventions as extra degeneracies,
together with their inverses and structured simplicial homotopy equivalences.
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
