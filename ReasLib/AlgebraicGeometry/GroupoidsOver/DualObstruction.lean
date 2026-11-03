/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation.FixedObject
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation

/-!
# Dual obstruction data at a finite-type object

An unbounded complex, a tangent comparison, and natural obstruction classes
at an affine finite-type object of a category fibred in groupoids.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {A : Type u} [CommRing A]

variable {S : Scheme.{u}} [IsLocallyNoetherian S]

variable {X : GroupoidsOver S} 

namespace DualObstruction

end DualObstruction

end AlgebraicGeometry.GroupoidsOver
