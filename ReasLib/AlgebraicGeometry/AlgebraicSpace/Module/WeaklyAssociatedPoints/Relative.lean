/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.LocallyNoetherian

/-!
# Relative weak association along fibres

Weak association of a quasi-coherent module to a point of the source of a
morphism of algebraic spaces, measured on residue-field fibres, étale charts of
the fibre product, and field-valued fibres.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RelativeWeakAss

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The projection of a residue-field fibre to the source. -/
def residueFiberι (f : X ⟶ Y) {V : Over S} (a : ofOver V ⟶ Y) (v : V.left) :
    residueFiberOver f a v ⟶ X :=
  fieldFiberι f ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v)).map a)

/-- `residueFiberι f a v` is the fibre projection of the residue-field point of
`v`, mapped to `Y`. -/
theorem residueFiberι_eq (f : X ⟶ Y) {V : Over S} (a : ofOver V ⟶ Y) (v : V.left) :
    residueFiberι f a v =
      fieldFiberι f
        ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v)).map a) :=
  rfl

/-- The composite `U → X ×_Y V → X`. -/
def chartToSource (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) : ofOver U ⟶ X :=
  b ≫ Limits.pullback.fst f a

/-- `chartToSource f b` is postcomposition of `b` with the first projection of
`X ×_Y V`. -/
theorem chartToSource_eq (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) :
    chartToSource f b = b ≫ Limits.pullback.fst f a :=
  rfl

/-- The composite `U → X ×_Y V → V`. -/
def chartToTarget (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) : ofOver U ⟶ ofOver V :=
  b ≫ Limits.pullback.snd f a

/-- `chartToTarget f b` is postcomposition of `b` with the second projection of
`X ×_Y V`. -/
theorem chartToTarget_eq (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) :
    chartToTarget f b = b ≫ Limits.pullback.snd f a :=
  rfl

/-- The residue-field fibre `U_v` of an étale chart `U → X ×_Y V`. -/
def chartFiber (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) (v : V.left) : AlgebraicSpace S :=
  fieldFiber (chartToTarget f b)
    (FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v))

/-- `chartFiber f b v` is the fibre of `U → V` over the residue-field point of
`v`. -/
theorem chartFiber_eq (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) (v : V.left) :
    chartFiber f b v =
      fieldFiber (chartToTarget f b)
        (FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v)) :=
  rfl

/-- The projection of `U_v` to `U`. -/
def chartFiberι (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) (v : V.left) :
    chartFiber f b v ⟶ ofOver U :=
  fieldFiberι (chartToTarget f b)
    (FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v))

/-- `chartFiberι f b v` is the fibre projection of `U_v` to `U`. -/
theorem chartFiberι_eq (f : X ⟶ Y) {V U : Over S} {a : ofOver V ⟶ Y}
    (b : ofOver U ⟶ Limits.pullback f a) (v : V.left) :
    chartFiberι f b v =
      fieldFiberι (chartToTarget f b)
        (FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint v)) :=
  rfl

namespace existsEtale

end existsEtale

namespace forallEtale

end forallEtale

namespace existsOverPullback

end existsOverPullback

namespace forallOverPullback

end forallOverPullback

namespace existsField

end existsField

namespace ofMono

end ofMono

namespace existsEtaleAss

end existsEtaleAss

namespace forallEtaleAss

end forallEtaleAss

end AlgebraicGeometry.AlgebraicSpace.Modules.RelativeWeakAss
