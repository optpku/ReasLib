/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldLocalHomStalk
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Geometric stalks and underlying Galois modules

For a field `k`, `stalk` takes a module sheaf on the small étale site of
`Spec k` to its module-valued fibre at the point defined by an algebraic
closure. The functor `stalkAb` then forgets the scalar action, while
`underlyingRepresentation` forgets the Galois action on a discrete
representation and returns its underlying module.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldFiniteHomStalk
variable (k : Type u) [Field k]

/-- The actual module-valued geometric stalk; it does not take Galois invariants. -/
def stalk (R : Type (u + 1)) [Ring R] :
    Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R :=
  (FieldModuleDescent.point k).sheafFiber

def stalkAb (R : Type (u + 1)) [Ring R] := stalk k R ⋙ forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}

def underlyingRepresentation (R : Type (u + 1)) [Ring R] :
    DiscreteModuleCat R Gal(AlgebraicClosure k/k) ⥤ ModuleCat.{u + 1} R where
  obj M := M.obj.V
  map f := f.hom.hom
  map_id := by intros; rfl
  map_comp := by intros; rfl

variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]
variable (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))

variable [hF : Finite ((stalk k R).obj F)]

end FieldFiniteHomStalk
