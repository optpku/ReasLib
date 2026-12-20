/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.EpiMono
public import ReasLib.LinearAlgebra.LinearMap.CoefficientIdeal
public import ReasLib.LinearAlgebra.ProductRange

/-!
# The product-splitting locus of a split linear map

For a split map into a binary product, a chosen retraction determines two projectors of the
source.  The two cross-coordinate maps measure whether the image is a product of submodules.
Their coefficient ideals define a closed splitting locus, independent of the chosen retraction.
@stack 0F80
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v

namespace LinearMap.ProductRange

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N₁ : Type v} [AddCommGroup N₁] [Module R N₁]
variable {N₂ : Type v} [AddCommGroup N₂] [Module R N₂]

/-- The endomorphism of the source obtained by projecting to the first target factor and then
using a chosen retraction. -/
@[stacks 0F80 "first splitting projector"]
def fstProjector (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] M :=
  (r.comp (LinearMap.inl R N₁ N₂)).comp ((LinearMap.fst R N₁ N₂).comp s)

/-- The endomorphism of the source obtained by projecting to the second target factor and then
using a chosen retraction. -/
@[stacks 0F80 "second splitting projector"]
def sndProjector (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] M :=
  (r.comp (LinearMap.inr R N₁ N₂)).comp ((LinearMap.snd R N₁ N₂).comp s)

/-- The first target coordinate contributed by the second projector. -/
@[stacks 0F80 "first cross-coordinate map"]
def fstCross (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] N₁ :=
  ((LinearMap.fst R N₁ N₂).comp s).comp (sndProjector s r)

/-- The second target coordinate contributed by the first projector. -/
@[stacks 0F80 "second cross-coordinate map"]
def sndCross (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : M →ₗ[R] N₂ :=
  ((LinearMap.snd R N₁ N₂).comp s).comp (fstProjector s r)

/-- The ideal cutting out the locus where a split pair-valued map has product-shaped image. -/
@[stacks 0F80 "product-splitting ideal"]
def splittingIdeal (s : M →ₗ[R] N₁ × N₂) (r : N₁ × N₂ →ₗ[R] M) : Ideal R :=
  coefficientIdeal (fstCross s r) + coefficientIdeal (sndCross s r)

/-- A retraction of a pair-valued linear map, recorded at the linear-map level. -/
@[stacks 0F80 "linear retraction of a product-valued map"]
def Retraction (s : M →ₗ[R] N₁ × N₂) :=
  { r : N₁ × N₂ →ₗ[R] M // r.comp s = LinearMap.id }

/-- The canonical product-splitting locus ideal, defined as the infimum of the splitting ideals
attached to all retractions.  If no retraction exists, this has the standard empty-infimum value
`⊤`. -/
@[stacks 0F80 "canonical product-splitting locus ideal"]
def locusIdeal (s : M →ₗ[R] N₁ × N₂) : Ideal R :=
  ⨅ r : Retraction s, splittingIdeal s r.1

end LinearMap.ProductRange
