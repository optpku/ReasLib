/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Spectra of indexed products

This file owns restriction from an indexed product of rings to a subproduct and the induced
closed immersion of spectra.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.ProductSpectrum

/-- The spectrum of an indexed product of rings. -/
@[stacks 03DP]
noncomputable abbrev family {ι : Type u} (R : ι → CommRingCat.{v}) : Scheme.{max u v} :=
  Spec (CommRingCat.of ((i : ι) → R i))

/-- The spectrum of the product over the indices in `J`. -/
@[stacks 03DP]
noncomputable abbrev subfamily {ι : Type u} (R : ι → CommRingCat.{v})
    (J : Set ι) : Scheme.{max u v} :=
  Spec (CommRingCat.of ((j : J) → R j))

/-- Restriction from the full product of rings to the subproduct indexed by `J`. -/
@[stacks 03DP "restriction to a product subfamily"]
def restriction {ι : Type u} (R : ι → CommRingCat.{v}) (J : Set ι) :
    ((i : ι) → R i) →+* ((j : J) → R j) :=
  RingHom.pi fun j : J ↦ Pi.evalRingHom (fun i ↦ R i) j.1

/-- The canonical morphism from the spectrum of a subproduct to the spectrum of the ambient
product. -/
@[stacks 03DP "inclusion of a product-spectrum subfamily"]
noncomputable abbrev inclusion {ι : Type u} (R : ι → CommRingCat.{v}) (J : Set ι) :
    subfamily R J ⟶ family R :=
  Spec.map (CommRingCat.ofHom (restriction R J))

/-- The factors met by a morphism into the spectrum of an indexed product. -/
@[stacks 03DP "support in a product spectrum"]
def support {ι : Type u} (R : ι → CommRingCat.{v})
    {X : Scheme.{max u v}} (f : X ⟶ family R) : Set ι :=
  {i | ∃ x : X, ∃ y : subfamily R ({i} : Set ι),
    f.base x = (inclusion R ({i} : Set ι)).base y}

end AlgebraicGeometry.Scheme.ProductSpectrum
