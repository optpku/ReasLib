/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic

/-!
# Morphisms of two-periodic endomorphism complexes

A two-periodic endomorphism complex uses the same underlying object in both degrees.
A morphism between two such complexes is a single map of the underlying objects
that intertwines the degree-zero differentials and the degree-one differentials.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A morphism of two-periodic endomorphism complexes is one map commuting with both
differentials. -/
structure Hom (K L : TwoPeriodicEndomorphism C) where
  /-- The underlying morphism in the ambient category. -/
  hom : K.X ⟶ L.X
  /-- Compatibility with the differential from degree `0` to degree `1`. -/
  comm₀ : hom ≫ L.d₀ = K.d₀ ≫ hom
  /-- Compatibility with the differential from degree `1` to degree `0`. -/
  comm₁ : hom ≫ L.d₁ = K.d₁ ≫ hom

namespace Hom

end Hom

end CategoryTheory.TwoPeriodicEndomorphism
