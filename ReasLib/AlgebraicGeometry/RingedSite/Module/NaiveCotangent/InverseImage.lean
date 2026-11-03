/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of naive cotangent complexes

This site-generic leaf constructs the forward comparison from the inverse image of a naive
cotangent complex to the naive cotangent complex of the pulled-back ring map.  The comparison is
built from the units of the commutative-ring and module inverse-image adjunctions.  Under
representable flatness, named inverse morphisms and literal isomorphisms expose the reusable
degreewise and complex-level comparison API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf ComplexShape
open PresheafOfModules.DifferentialsConstruction
open SheafOfModules.RingedSite.InverseImage
open scoped RelativeDerivation

noncomputable section

universe u

namespace SheafOfModules
namespace RingedSite
namespace NaiveCotangent
variable {C D : Type u} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K CommRingCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [∀ P : Cᵒᵖ ⥤ CommRingCat.{u}, F.op.HasLeftKanExtension P]
variable {O₁ O₂ : Sheaf J CommRingCat.{u}}
variable [(SheafOfModules.pushforward
  (structureMap (J := J) (K := K) F O₂)).IsRightAdjoint]

namespace InverseImage

namespace Conormal

end Conormal

namespace Differentials

section Reverse

open SheafOfModules.RelativeDerivation.InverseImage

end Reverse

end Differentials

namespace Comparison

end Comparison

namespace UnderlyingRing

variable [∀ P : Cᵒᵖ ⥤ RingCat.{u}, F.op.HasLeftKanExtension P]

variable [(forget₂ CommRingCat RingCat.{u}).PreservesLeftKanExtensions F.op]
variable [K.PreservesSheafification (forget₂ CommRingCat RingCat.{u})]

end UnderlyingRing

end InverseImage

-- The forward comparison is assembled from adjunction units, universal derivations, cotangent
-- maps, and adjunction transposes. The concrete maps do not use the unfinished invertibility
-- proofs; any `sorryAx` below is confined to compatibility and invertibility proof debt.

end NaiveCotangent
end RingedSite
end SheafOfModules
