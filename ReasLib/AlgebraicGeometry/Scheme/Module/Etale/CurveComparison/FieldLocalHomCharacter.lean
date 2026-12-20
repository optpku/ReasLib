/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldLocalHomStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualNormalizedRootsTrace

/-!
# Finite Galois modules for local Hom and characters

The definition `finiteInput` regards a discrete representation of the Galois
group of an algebraic closure as an object of the full subcategory of finite
type modules when its underlying module is finite. The module also imports the
local Hom stalk and character-duality constructions used with such inputs.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldLocalHomCharacter
variable (k : Type u) [Field k]
variable (n : ℕ) [hnzero : NeZero n]
variable {R : Type (u + 1)} [Ring R] [Finite R]
variable (h : ActualRootsModule.Coeff.{u} n →+* R)
variable (hc : ∀ (a : ActualRootsModule.Coeff.{u} n) (r : R), h a * r = r * h a)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]
variable (B : DiscreteModuleCat R Gal(AlgebraicClosure k/k))

/-- The finite input wrapper retains exactly the given representation. -/
def finiteInput [Finite B.obj.V] : (finiteTypeDiscreteModule R Gal(AlgebraicClosure k/k)).FullSubcategory :=
  ⟨B, by
    change Module.Finite R B.obj.V
    infer_instance⟩

end FieldLocalHomCharacter
