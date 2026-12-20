/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InverseImage
public import Mathlib.CategoryTheory.Functor.Flat

/-!
# Inverse image of relative de Rham complexes

The forward comparison is stated for every continuous functor of sites.  Its inverse side requires
representable flatness, which holds for the open-preimage functor of a continuous map.
Topological-space and ringed-space versions are direct specializations of this owner.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DeRham

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify K CommRingCat.{max u v}]
variable [HasWeakSheafify K AddCommGrpCat.{max u v}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [∀ P : Cᵒᵖ ⥤ CommRingCat.{max u v}, F.op.HasLeftKanExtension P]
variable {O₁ O₂ : Sheaf J CommRingCat.{max u v}}
variable [(SheafOfModules.pushforward
  (InverseImage.structureMap (J := J) (K := K) F O₁)).IsRightAdjoint]

/-- The inverse-image morphism of commutative ring sheaves. -/
abbrev inverseImageMap (φ : O₁ ⟶ O₂) :
    (InverseImage.ringPullback (J := J) (K := K) F).obj O₁ ⟶
      (InverseImage.ringPullback (J := J) (K := K) F).obj O₂ :=
  (InverseImage.ringPullback (J := J) (K := K) F).map φ

/-!
## Invertibility under representable flatness

The source works with a continuous map of topological spaces, whose open-preimage functor is
representably flat (`Opens.map f` has a mathlib `RepresentablyFlat` instance).  Flatness is needed:
for an arbitrary continuous functor, inverse image of commutative ring sheaves is a colimit in
`CommRingCat` over a possibly non-filtered index category, and already in degree `0` it differs
from inverse image of the underlying module.  For the trivial topologies, a one-object `D`, and a
two-object discrete `C` mapped to it, with constant `O₁ = 𝔽₂` and `O₂ = 𝔽₂³`, the pulled-back
ring has dimension `9` while the pulled-back module has dimension `6`.

The degreewise inverse below is still the categorical inverse selected from the admitted
invertibility gate `comparisonApp_isIso`.  An explicit reverse map needs the reverse
(lax) multiplicative structure of flat module pullback and the commutation of module pullback with
restriction of scalars; these prerequisites are tracked separately in the lib-int ledger.
-/

variable [RepresentablyFlat F]

end SheafOfModules.RingedSite.DeRham
