/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Affine base-change geometry for algebraization setups

The affine scheme, inverse-image open, and ideal-sheaf data induced by a ring map out of
the base ring of an affine algebraization setup.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (S : AffineAlgebraizationSetup A)
variable (A' : Type u) [CommRing A'] [Algebra A A']

/-- The affine scheme `Spec A'` obtained after changing the base ring from `A` to `A'`. -/
abbrev baseChangeSpec (S : AffineAlgebraizationSetup A) : Scheme :=
  Spec (CommRingCat.of A')

/-- The morphism `Spec A' ⟶ S.X` induced by the algebra map `A ⟶ A'`. -/
def baseChangeMap : S.baseChangeSpec A' ⟶ S.X :=
  Spec.map (CommRingCat.ofHom (algebraMap A A'))

/-- The inverse image of `S.U` in `Spec A'`. -/
def baseChangeOpen : (S.baseChangeSpec A').Opens :=
  S.baseChangeMap A' ⁻¹ᵁ S.U

/-- The morphism from the inverse-image open to `S.U` induced by base change. -/
def baseChangeOpenMap : (S.baseChangeOpen A').toScheme ⟶ S.U.toScheme :=
  (S.baseChangeMap A').resLE S.U (S.baseChangeOpen A') le_rfl

/-- The pullback to `Spec A'` of the ideal-sheaf datum associated to `S.I`. -/
noncomputable def baseChangeIdealSheaf : (S.baseChangeSpec A').IdealSheafData :=
  (Scheme.idealSheafDataOfIdealOnSpec S.I).comap (S.baseChangeMap A')

end AlgebraicGeometry.AffineAlgebraizationSetup
