/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Pairing
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.TensorComparison

/-!
# The unit-normalized proper trace pairing

The identification of the affine-derived field object with the ground field is
the inverse of the specified degree-zero derived-sections unit. No arbitrary
isomorphism of one-dimensional vector spaces is selected.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Hom
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

open RingedSpace.ModuleDerived.KFlat CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

open RingedSpace.ModuleDerived.KFlat
open CategoryTheory.MonoidalClosed

variable {k : Type u} [Field k] {X : Scheme.{u}}
variable (q : X ⟶ Spec (CommRingCat.of k)) [IsProper q]

open DerivedCategory.TStructure

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
