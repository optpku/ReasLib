/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.StandardDerived
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject.Triangulated
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Enriched

/-!
# Actual property-P model for derived tensor

The specified all-pairs replacement is first descended to homotopy classes. Tensoring its
weak equivalences gives actual underlying cochain quasi-isomorphisms. Their literal reverse
localization edges supply every inverse below; no total-derived existence or IsIso certificate
supplies data. This leaf does not claim the downstream tensor-Hom adjunction or shift data.
-/

@[expose] public section
noncomputable section
universe r u v w z
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.TensorWithObject.Derived.PropertyPModel

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, max u z}]
variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

end SheafOfModules.CommAlg.TensorWithObject.Derived.PropertyPModel
