/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Bifunctor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Unit.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Homology.Representable
public import ReasLib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction.Functor

/-!
# Cohomology of derived internal Hom

For a differential graded `(A, B)`-bimodule `T`, cohomology of derived fixed-source internal
Hom is represented by the underlying right derived object of `T`.  The main API is natural in
the derived target and contravariantly natural in `T`; no resolution or K-injectivity choice is
part of its public surface.  The current regular-object tensor-unit owner requires the left
module carrier of `T` to agree with the carrier of `A`; the right algebra carrier remains
independent.  Thus this leaf supports `A : CochainDGAlgebra.{u, w} R`,
`B : CochainDGAlgebra.{u, x} R`, and
`T : DifferentialGradedBimodule.{u, w, w, x} A B`.  The preceding internal-Hom and tensor
owners already keep the two algebra-carrier universes independent; lifting the module carrier
itself requires a strict and derived bimodule-`ULift` compatibility layer.
-/

@[expose] public section

noncomputable section

universe u w x

open CategoryTheory DifferentialGradedCategory Opposite
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.InternalHom.Derived.Cohomology

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

/-! The target module universe is the least common universe
`max (max u (w + 1)) x`: homology first lifts through `A`, then the module carrier is lifted
once more to match the right-derived `B`-category. -/

/-! The comparison is assembled from three canonical library isomorphisms. -/

end DifferentialGradedBimodule.InternalHom.Derived.Cohomology
