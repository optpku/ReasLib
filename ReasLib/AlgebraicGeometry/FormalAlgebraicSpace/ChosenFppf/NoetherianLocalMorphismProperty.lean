/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.LocalTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.EtaleCover
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Morphism
public import ReasLib.RingTheory.Topology.Noetherian.LocalMorphismProperty

/-!
# Local properties of locally Noetherian formal algebraic space morphisms

Properties of continuous maps of Noetherian adic rings can be tested by
compatible formal-spectrum presentations and affine étale charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.AffineFormalAlgebraicSpace
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

noncomputable section

universe u v

namespace AlgebraicGeometry

end AlgebraicGeometry

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop)

namespace correspondsTo

variable {P}

end correspondsTo

namespace etaleAffineLocally

end etaleAffineLocally

namespace existsCoverOnTarget

end existsCoverOnTarget

namespace existsCoverOnSource

end existsCoverOnSource

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable (P : ∀ {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsAdicRing A] [IsNoetherianRing A]
    [CommRing B] [TopologicalSpace B] [IsAdicRing B] [IsNoetherianRing B],
    (B →+* A) → Prop)
variable (f : X ⟶ Y)

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian
