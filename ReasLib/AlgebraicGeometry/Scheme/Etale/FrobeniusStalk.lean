/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import ReasLib.FieldTheory.Finite.ArithmeticFrobenius
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisAction
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.FiniteField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# Geometric stalks above rational points

A `k`-rational point lifts to a geometric point by extending scalars to the
algebraic closure of `k`. The module also defines the automorphism of the spectrum
of that closure induced by an element of its Galois group over `k`.

For a small étale sheaf of modules over `ZMod (ℓ ^ n)`, the geometric stalk is
taken in the category of modules. When the forgetful functor preserves filtered
colimits, the underlying type of that stalk is canonically isomorphic to the
fibre of the underlying type-valued presheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u v w

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The spectrum automorphism induced by a Galois element of `AlgebraicClosure k / k`. -/
def specGaloisIso (σ : Gal(AlgebraicClosure k/k)) :
    Spec (CommRingCat.of (AlgebraicClosure k)) ≅
      Spec (CommRingCat.of (AlgebraicClosure k)) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

/-- The scheme morphism `Spec (AlgebraicClosure k) ⟶ X` lying over a `k`-rational point. -/
def homSpecGeometric {X : SchemeOverField k} (x : 𝟙_ (SchemeOverField k) ⟶ X) :
    Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ X.left :=
  FieldExtension.specMap k (AlgebraicClosure k) ≫ x.left

/-- The geometric point of `X` lying over a `k`-rational point. -/
def geometricPointOfHomSpec {X : SchemeOverField k}
    (x : 𝟙_ (SchemeOverField k) ⟶ X) : Scheme.GeometricPoint X.left :=
  Scheme.GeometricPoint.of (AlgebraicClosure k) (homSpecGeometric x)

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry.Scheme.Etale

open SchemeOverField

variable {k : Type u} [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The geometric stalk of a small-étale sheaf of `ZMod (ℓ ^ n)`-modules, as a module. -/
def geometricModuleStalk {ℓ n : ℕ} {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (ℓ ^ n))))
    (s : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ X) :
    ModuleCat.{u} (ZMod (ℓ ^ n)) :=
  (Scheme.pointSmallEtale s).presheafFiber.obj F.1

/-- Forgetful comparison between the module-valued geometric stalk and the underlying
type-valued presheaf fibre. -/
def geometricStalkForgetIso {ℓ n : ℕ} {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (ℓ ^ n))))
    (s : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ X)
    [PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} (ZMod (ℓ ^ n))))] :
    (Scheme.pointSmallEtale s).presheafFiber.obj
        (F.1 ⋙ CategoryTheory.forget (ModuleCat.{u} (ZMod (ℓ ^ n)))) ≅
      (CategoryTheory.forget (ModuleCat.{u} (ZMod (ℓ ^ n)))).obj (geometricModuleStalk F s) :=
  ((Scheme.pointSmallEtale s).presheafFiberCompIso
    (CategoryTheory.forget (ModuleCat.{u} (ZMod (ℓ ^ n))))).app F.1

end AlgebraicGeometry.Scheme.Etale
