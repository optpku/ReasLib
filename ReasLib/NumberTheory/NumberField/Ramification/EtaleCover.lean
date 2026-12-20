/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
public import ReasLib.NumberTheory.NumberField.Ramification.Loci

/-!
# Étale covers from extensions of number fields

This file defines the morphism on spectra of rings of integers and its restriction over the
relative discriminant complement, together with the corresponding ramification properties.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped NumberField

noncomputable section

universe u

namespace NumberField.Ramification

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The morphism on spectra induced by the inclusion of rings of integers. -/
def specMap : Spec (.of (𝓞 L)) ⟶ Spec (.of (𝓞 K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))

/-- The restriction of the spectrum morphism over the relative discriminant complement. -/
def cover : (specMap K L ⁻¹ᵁ discriminantOpen K L).toScheme ⟶ discriminantOpen K L :=
  specMap K L ∣_ discriminantOpen K L

end NumberField.Ramification
