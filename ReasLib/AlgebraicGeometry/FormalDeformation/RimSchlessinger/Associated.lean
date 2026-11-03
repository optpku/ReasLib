/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.Associated
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms
public import ReasLib.CategoryTheory.Cofibered.IsoClassComparison

/-!
# Rim-Schlessinger for the associated functor of isomorphism classes

For a category cofibered in groupoids satisfying (RS), the associated functor
satisfies (RS) exactly when the two-fibre-product comparison is injective, or
equivalently when automorphisms lift along surjections or small extensions.

Every total-category morphism in a cofibered groupoid is cocartesian: its opposite
is Cartesian by the groupoid-fibration property, and reversing its universal
property gives the cocartesian universal property. For a morphism lifting a
specified base arrow, the lift identifies that arrow with its image under the
projection. Thus the cocartesian binders below are well-posedness certificates
for the induced automorphism homomorphisms, not additional restrictions on the
morphisms being quantified over.
-/

@[expose] public section

open CategoryTheory Functor Limits
open Fiber
open scoped CategoricalPullback

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
