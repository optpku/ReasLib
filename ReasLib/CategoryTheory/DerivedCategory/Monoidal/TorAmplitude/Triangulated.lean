/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Shift

/-!
# Tor-amplitude in distinguished triangles

Exact fixed-right derived tensoring sends distinguished triangles to distinguished triangles.
The standard t-structure bounds can therefore be propagated one endpoint at a time, and the
interval statements follow by combining the lower and upper APIs.

@stack 0655
@stack 08G2
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated
open ComplexShape

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory.DerivedTensor

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ (K L : CochainComplex C ℤ),
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]

namespace TorAmplitude.Lower

/- Proof strategy: tensor the distinguished triangle with each degree-zero test object and apply
the third-vertex `IsGE` theorem to the resulting distinguished triangle. -/

/- Proof strategy: tensor with each degree-zero test object and apply the middle-vertex `IsGE`
two-out-of-three theorem. -/

/- Proof strategy: tensor with each degree-zero test object and apply the first-vertex `IsGE`
two-out-of-three theorem. -/

end TorAmplitude.Lower

namespace TorAmplitude.Upper

/- Proof strategy: tensor the distinguished triangle with each degree-zero test object and apply
the third-vertex `IsLE` theorem. -/

/- Proof strategy: tensor with each degree-zero test object and apply the middle-vertex `IsLE`
two-out-of-three theorem. -/

/- Proof strategy: tensor with each degree-zero test object and apply the first-vertex `IsLE`
two-out-of-three theorem. -/

end TorAmplitude.Upper

/- Proof strategy: package `TorAmplitude.Lower.obj₂_of_distinguished` as extension closure. -/

/- Proof strategy: package `TorAmplitude.Upper.obj₂_of_distinguished` as extension closure. -/

/- Proof strategy: combine the lower- and upper-bound extension-closure instances pointwise. -/

/- Proof strategy: choose any interval for a zero object and use vanishing of all its tensor
tests. -/

/- Proof strategy: choose intervals for the outer vertices, enlarge both to one common interval,
and apply `TorAmplitude.obj₂_of_distinguished`. -/

/- Proof strategy: combine contains-zero, shift-stability, isomorphism-stability, and extension
closure using the standard `ObjectProperty.IsTriangulated` constructor. -/

namespace TorAmplitude

/- Proof strategy: apply the lower- and upper-bound third-vertex theorems and combine the two
bounds with `hasTorAmplitudeIn_iff`. -/

/- Proof strategy: apply the lower- and upper-bound middle-vertex theorems and combine the two
bounds with `hasTorAmplitudeIn_iff`. -/

/- Proof strategy: apply the lower- and upper-bound first-vertex theorems and combine the two
bounds with `hasTorAmplitudeIn_iff`. -/

end TorAmplitude

end

end CategoryTheory.DerivedCategory.DerivedTensor
