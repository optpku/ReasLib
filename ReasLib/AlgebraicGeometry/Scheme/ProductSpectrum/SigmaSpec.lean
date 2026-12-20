/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Coproduct.Subfamily
public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite product spectra as coproducts

This bridge compares a finite same-universe product spectrum with mathlib's canonical coproduct
of the factor spectra. The universe-polymorphic product-spectrum owner remains independent of
coproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.ProductSpectrum

variable {ι : Type u} (R : ι → CommRingCat.{u})

/-- For a finite family, mathlib's canonical `sigmaSpec` morphism as an isomorphism from the
coproduct of the factor spectra to the product spectrum. -/
@[stacks 03DP "finite product spectrum comparison"]
noncomputable def sigmaSpecIso [Finite ι] :
    (∐ fun i ↦ Spec (R i)) ≅ family R :=
  asIso (sigmaSpec R)

namespace sigmaSpecIso

/-- The finite `sigmaSpec` isomorphism restricted to a chosen subfamily. -/
@[stacks 03DP "finite subfamily spectrum comparison"]
noncomputable abbrev subfamily (J : Set ι) [Finite J] :
    Coproduct.subfamily (fun i ↦ Spec (R i)) J ≅ ProductSpectrum.subfamily R J :=
  ProductSpectrum.sigmaSpecIso (fun j : J ↦ R j)

end sigmaSpecIso

/-- The order isomorphism on scheme subobjects induced by the finite `sigmaSpec`
identification. -/
@[stacks 03DP "subobjects under the finite spectrum comparison"]
noncomputable def subobjectOrderIso [Finite ι] :
    Subobject (∐ fun i ↦ Spec (R i)) ≃o Subobject (family R) :=
  Subobject.mapIsoToOrderIso (sigmaSpecIso R)

/-- For a finite family, transport a morphism to a product spectrum across the canonical
`sigmaSpec` isomorphism to the corresponding coproduct. -/
@[stacks 03DP "morphism transport to coproduct"]
noncomputable abbrev toCoproduct [Finite ι] {X : Scheme.{u}}
    (f : X ⟶ family R) : X ⟶ ∐ fun i ↦ Spec (R i) :=
  f ≫ (sigmaSpecIso R).inv

end AlgebraicGeometry.Scheme.ProductSpectrum
