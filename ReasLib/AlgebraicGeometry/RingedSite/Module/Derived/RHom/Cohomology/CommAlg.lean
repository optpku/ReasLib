/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Enriched
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived.Cohomology.Over

/-!
# Derived Hom cohomology for module sheaves over an algebra sheaf

This file is the coefficient-generic CommAlg façade for the explicit-base-ring cohomology
owner.  The K-injective model, localization, and representability data remain owned by
`CategoryTheory.CochainComplex.Enriched.Over.RHom.Cohomology`; this leaf only specializes that
API to `SheafOfModules.CommAlg.Modules`.
-/

@[expose] public section

noncomputable section

universe r u v w z g

open CategoryTheory
open CategoryTheory.CochainComplex
open scoped SheafOfModules.CommAlg

namespace SheafOfModules.CommAlg.Derived.RHom.Cohomology

-- Use the existing standard localization for the actual underlying ring-sheaf carrier.

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [UnivLE.{max u v, z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

section DerivedHom

end DerivedHom

section Representation

variable [IsGrothendieckAbelian.{g}
  (SheafOfModules.CommAlg.Modules.{r, u, v, w, z} O)]

end Representation

section Model

section DerivedHom

end DerivedHom

end Model

end SheafOfModules.CommAlg.Derived.RHom.Cohomology
