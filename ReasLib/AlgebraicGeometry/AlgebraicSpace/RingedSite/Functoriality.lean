/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary

/-!
# Functoriality of small étale ringed topoi of algebraic spaces

The canonical morphism of small étale ringed topoi respects composition and identities.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

namespace EtaleTopos

end EtaleTopos

end AlgebraicGeometry.AlgebraicSpace
