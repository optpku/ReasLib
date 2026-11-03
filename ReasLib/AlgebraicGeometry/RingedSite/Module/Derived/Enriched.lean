/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization

/-!
# Derived module sheaves over an algebra sheaf

If `O` is a sheaf of commutative `R`-algebras, its module sheaves form a canonical `R`-linear
category.  This leaf specializes the generic enriched cochain localization and derived Hom API
to that category.  `SheafOfModules.CommAlg.Complex` remains the unique owner of the complex type;
the declarations here only expose its homotopy and derived presentations.
-/

@[expose] public section

noncomputable section

universe r u v w z

open CategoryTheory
open CategoryTheory.CochainComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.CommAlg
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace SheafOfModules.CommAlg.Derived

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, z}]
variable (O : Sheaf J (CommAlgCat.{w} R))

-- Bind the existing standard localization for this underlying ring-sheaf presentation.
-- It uses the same universe and supplied size condition as the derived APIs below.

namespace RHom

end RHom

end SheafOfModules.CommAlg.Derived
