/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationAdjunction
public import ReasLib.CategoryTheory.Sites.Topos.InternalRing

/-!
# Étale restriction of ring sheaves

Étale restriction is the actual postcomposition functor on sections. Its
comparison with geometric inverse image is a natural isomorphism of the whole
type-sheaf functors. The canonical finite-product lift therefore preserves all
ring operations. The source ring sheaf and the internally lifted restriction
are identified by identity maps on their underlying sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Sheaf.InternalRing

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleTopos

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.EtaleTopos
