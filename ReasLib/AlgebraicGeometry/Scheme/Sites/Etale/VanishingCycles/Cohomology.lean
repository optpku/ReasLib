/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles.Cospecialization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Sections

/-!
# Étale sections and geometric fibers for vanishing cycles

This module re-exports the cospecialization setup for vanishing cycles, including
the projection from the geometric fiber to the fiber over the strict henselization.
It also re-exports the derived-sections setup for abelian étale sheaves and the
comparison of global sections with global sections of a direct image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.EtaleVanishingCycles
open DerivedCategory.TStructure Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.EtaleVanishingCycles

variable {X S : Scheme.{u}} (f : X ⟶ S) (sbar : GeometricPoint S)
variable (Rsh : Type u) [CommRing Rsh]
variable [Algebra (S.presheaf.stalk sbar.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk sbar.image) Rsh]
variable (tbar : GeometricPoint (strictHenselizationScheme S sbar Rsh))
variable (iS : Spec (.of sbar.K) ⟶ strictHenselizationScheme S sbar Rsh)
variable (hiS : iS ≫ strictHenselizationMap S sbar Rsh = sbar.hom)

variable (K : Complexes X) (hK : t.plus K) 

end AlgebraicGeometry.Scheme.EtaleVanishingCycles
