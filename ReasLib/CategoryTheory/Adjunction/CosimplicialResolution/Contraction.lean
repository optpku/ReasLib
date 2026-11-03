/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.CosimplicialResolution.Construction
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.ExtraCodegeneracy.Homotopy
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.LastExtraCodegeneracy.Homotopy
public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.ExtraCodegeneracy

/-!
# Contracting cosimplicial resolutions from adjunctions

The adjunction counit supplies the final-coface contraction after postcomposition by the left
adjoint and the zeroth-coface contraction after precomposition by the right adjoint. This leaf
specializes the generic extra-codegeneracy owners and retains the resulting concrete
retractions and structured cosimplicial homotopy equivalences.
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
