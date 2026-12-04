/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint

/-!
# The diagonal for relative dualizing complexes

For a morphism `f : X ⟶ S`, `topDiagonal` presents the diagonal of
`f` as a morphism from `X` to the open subscheme given by the entire
fiber product `X ×[S] X`. It composes the usual diagonal with the inverse
of the canonical isomorphism from that open subscheme to the fiber product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

/-- The diagonal of `f`, regarded as a morphism to the top open of `X ×[S] X`. -/
def topDiagonal {X S : Scheme.{u}} (f : X ⟶ S) :
    X ⟶ (⊤ : (pullback f f).Opens).toScheme :=
  pullback.diagonal f ≫ (pullback f f).topIso.inv

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
