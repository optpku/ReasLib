/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.KProjective
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction

/-!
# Underived Models for Derived Internal Hom

When fixed-source internal Hom already sends quasi-isomorphisms to isomorphisms, its derived
unit is invertible. K-projectivity of the source as a right module is the intrinsic condition;
property P is a reusable sufficient criterion.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.InternalHom

variable {R : Type u} [CommRing R]

section General

variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end General

/- The regular-cell K-projective and property-P owners require the DGA and DG-module carriers
to lie in the same universe; that common universe need not be the base-ring universe. -/
section SameCarrier

variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, v} R}

end SameCarrier

end DifferentialGradedBimodule.InternalHom
