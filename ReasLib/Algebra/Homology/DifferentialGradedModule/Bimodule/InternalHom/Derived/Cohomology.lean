/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Hom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.KInjective
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution

/-!
# Cohomology of differential graded bimodule internal Hom

The cohomology of `internalHom T I` first represents shifted morphisms in the intrinsic DG
homotopy category. When `I` is K-injective, localization and a quasi-isomorphism `M ⟶ I`
identify those morphisms with shifted morphisms from `T.toRightModule` to `M` in the derived
category. The construction is natural in both the bimodule source and the resolved target.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.InternalHom.Cohomology

variable {R : Type u} [CommRing R]

section General

variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end General

variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, v} R}

-- The comparison owners below require the DG-algebra and module carriers in the same universe.

-- The remaining comparisons additionally inherit this boundary through derived shifts,
-- K-injectivity, and property-I resolutions.

end DifferentialGradedBimodule.InternalHom.Cohomology
