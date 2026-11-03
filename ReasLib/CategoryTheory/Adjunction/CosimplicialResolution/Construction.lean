/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Evaluation
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Constructing cosimplicial resolutions from adjunctions

An adjunction determines a monad and hence a canonical augmented cosimplicial resolution. This
leaf owns its degree, coface, codegeneracy, and coaugmentation formulas, together with the two
functor-level compositions and their uncontracted pointwise evaluations.
-/

@[expose] public section

open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe uC uD vC vD

namespace CategoryTheory

namespace Adjunction.CosimplicialResolution

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable {L : C ⥤ D} {R : D ⥤ C}

end Adjunction.CosimplicialResolution

end CategoryTheory
