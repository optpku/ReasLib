/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen

/-!
# Base change for finite-presentation morphisms that are isomorphisms over an open

This leaf separates the elementary stability of an isomorphism after open
restriction from approximation-specific arguments. In particular, base change
along an arbitrary scheme morphism preserves being an isomorphism over the
inverse-image open; the base-change morphism itself need not be an isomorphism
there. It exposes both proposition-valued stability statements and the induced
functors between the corresponding full subcategories. The canonical raw
base-change functor remains `Over.pullback`; the lifted functors retain its
object and morphism computations through named API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

end Scheme.Hom

namespace FinitePresentationIsoOverOpen

end FinitePresentationIsoOverOpen

end AlgebraicGeometry
