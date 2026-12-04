/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldLocalHomCharacter
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LocalHomSingleTarget
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldHomNormalizedTrace

/-!
# Character cochains over a field

This module reexports local Hom and character-duality infrastructure for
discrete Galois modules, together with the cochain construction that places a
target in degree two. It also exposes the imports used to compare the Hom
target with the normalized roots-of-unity trace.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldCharacterCochain
variable (k : Type u) [Field k]
variable {R : Type (u + 1)} [Ring R] [Finite R]
variable (B : ChainComplex (DiscreteModuleCat R Gal(AlgebraicClosure k/k)) ℕ)
variable [hB : ∀ i : ℕ, Finite (B.X i).obj.V]

variable (n : ℕ) [NeZero n]
variable (h : ActualRootsModule.Coeff.{u} n →+* R)
variable (hc : ∀ (a : ActualRootsModule.Coeff.{u} n) (r : R), h a * r = r * h a)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]

end FieldCharacterCochain
