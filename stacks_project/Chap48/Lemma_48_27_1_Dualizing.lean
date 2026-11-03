/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u

/- Compatibility: proper pushforward to Spec of a field is left adjoint. -/

/- Compatibility: chosen proper dualizing complex over a field. -/

/- Compatibility: unfolding of the chosen proper dualizing complex. -/

/- Compatibility: comparison of the chosen right adjoint with a supplied adjunction. -/

/- Compatibility: Krull-dimension index of a proper scheme over a field. -/
#check (AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex.dimensionIndex :
    ∀ {k : Type u} [Field k] {X : Scheme.{u}}
      (f : X ⟶ Spec (CommRingCat.of k)), ℕ)

/- Compatibility: unfolding of the dimension index. -/
#check (AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex.dimensionIndex_def :
    ∀ {k : Type u} [Field k] {X : Scheme.{u}}
      (f : X ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex.dimensionIndex f =
        ((topologicalKrullDim X).unbotD 0).toNat)

/- Compatibility: dualizing module of a proper scheme over a field. -/

/- Compatibility: unfolding of the dualizing module. -/

