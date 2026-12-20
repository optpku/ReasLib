/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProductSpectrum
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monomorphisms into spectra of finite products of fields
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra

/-- The spectrum of the product of a family of fields. -/
@[stacks 03DP "product field-spectrum family"]
noncomputable abbrev family {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)] :
    Scheme.{max u v} :=
  ProductSpectrum.family (fun i ↦ CommRingCat.of (k i))

/-- The spectrum of the product of the fields whose indices lie in `J`. -/
@[stacks 03DP "product field-spectrum subfamily"]
noncomputable abbrev subfamily {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    (J : Set ι) : Scheme.{max u v} :=
  ProductSpectrum.subfamily (fun i ↦ CommRingCat.of (k i)) J

/-- The canonical inclusion of a subproduct of fields into the full product spectrum. -/
@[stacks 03DP "product field-spectrum inclusion"]
noncomputable abbrev inclusion {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    (J : Set ι) : subfamily k J ⟶ family k :=
  ProductSpectrum.inclusion (fun i ↦ CommRingCat.of (k i)) J

/-- The factors met by a morphism into the spectrum of a product of fields. -/
@[stacks 03DP "support in a product of field spectra"]
def support {ι : Type u} (k : ι → Type v) [∀ i, Field (k i)]
    {X : Scheme.{max u v}} (f : X ⟶ family k) : Set ι :=
  ProductSpectrum.support (fun i ↦ CommRingCat.of (k i)) f

/- The target-free companion is kept separate from the over-category statement so downstream
arguments can consume an ordinary scheme isomorphism without unpacking its map to `family k`. -/

end AlgebraicGeometry.Scheme.ProductSpectrum.FieldSpectra
