/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.VectorBundleLocus
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Rigidified
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RigidifiedPicard

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable (σ : Spec (CommRingCat.of k) ⟶ X.left)
variable (hσ : σ ≫ X.hom = 𝟙 _)

end AlgebraicGeometry.RigidifiedPicard
