/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Homotopy
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical presentation maps for a tower of ring sheaves

For a tower `O₁ ⟶ O₂ ⟶ O₃`, the canonical polynomial presentations are related in two
independent ways.  The first changes the generators along `O₂ ⟶ O₃` while keeping the
coefficient ring `O₁`; the second changes coefficients from `O₁` to `O₂` while keeping the
generators `O₃`.  Keeping these maps separate exposes the two functorial directions needed by
transitivity constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf

noncomputable section

universe u

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{u}}

/-- Lemma 17.31.5 (0E1Y): the canonical map `O₁[O₂] ⟶ O₁[O₃]` obtained by
sending each generator from `O₂` through `alpha : O₂ ⟶ O₃`. -/
@[stacks 0E1Y "generator map between canonical presentations"]
noncomputable abbrev generatorMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk phi) ⟶
      FreeAlgebra.Presentation.underlying O₁ (Under.mk (phi ≫ alpha)) :=
  (FreeAlgebra.evaluation
    (Under.mk (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha))))
    (FreeAlgebra.Presentation.generators (Under.mk phi))
    ((sheafForget J).map alpha ≫
      FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)))).right

/-- Lemma 17.31.5 (0E1Y): the canonical map `O₁[O₃] ⟶ O₂[O₃]` obtained by
changing coefficients along `phi : O₁ ⟶ O₂` and fixing every generator from `O₃`. -/
@[stacks 0E1Y "coefficient map between canonical presentations"]
noncomputable abbrev coefficientMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk (phi ≫ alpha)) ⟶
      FreeAlgebra.Presentation.underlying O₂ (Under.mk alpha) :=
  (FreeAlgebra.evaluation
    (Under.mk (phi ≫ FreeAlgebra.Presentation.base O₂ (Under.mk alpha)))
    (FreeAlgebra.Presentation.generators (Under.mk (phi ≫ alpha)))
    (FreeAlgebra.Presentation.generator O₂ (Under.mk alpha))).right

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The presentation map factoring through `O₂`, regarded as a morphism between the canonical
presentations of `O₁ ⟶ O₂` and `O₂ ⟶ O₃`. -/
noncomputable abbrev constantMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk phi) ⟶
      FreeAlgebra.Presentation.underlying O₂ (Under.mk alpha) :=
  FreeAlgebra.Presentation.map O₁ (Under.mk phi) ≫
    FreeAlgebra.Presentation.base O₂ (Under.mk alpha)

-- The two polynomial-presentation maps are explicit adjunction constructions; only their
-- compatibility equations carry deferred proof obligations.

-- Any `sorryAx` below is confined to the `CommSq` proof fields; all three morphism fields of
-- each `Hom` are the explicit maps displayed above.

end SheafOfModules.RingedSite.NaiveCotangent.Presentation
