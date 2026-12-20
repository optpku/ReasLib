/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map

/-!
# Functoriality of canonical naive cotangent complexes

A commutative square of commutative-ring sheaves induces a canonical morphism between the
polynomial presentations and hence a morphism of naive cotangent complexes after extension of
scalars.  This file packages that frequently used specialization of the presentationwise API.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.NaiveCotangent

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {A B A' B' : Sheaf J CommRingCat.{w}}

/-- The map `A[B] ⟶ A'[B']` between canonical polynomial presentations induced by maps
`A ⟶ A'` and `B ⟶ B'`. -/
noncomputable def canonicalMiddle
    (α : A ⟶ B) (ρ : A ⟶ A') (β : A' ⟶ B') (φ : B ⟶ B') :
    FreeAlgebra.Presentation.underlying A (Under.mk α) ⟶
      FreeAlgebra.Presentation.underlying A' (Under.mk β) :=
  (FreeAlgebra.evaluation
    (Under.mk (ρ ≫ FreeAlgebra.Presentation.base A' (Under.mk β)))
    (FreeAlgebra.Presentation.generators (Under.mk α))
    ((sheafForget J).map φ ≫ FreeAlgebra.Presentation.generator A' (Under.mk β))).right

end SheafOfModules.RingedSite.NaiveCotangent

-- The polynomial-algebra map is explicit; proof debt in the packaged presentation and complex
-- maps is confined to commutative-square and cochain-map law fields.
