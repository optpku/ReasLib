/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation

/-!
# Formal disk maps into the affine-line involution quotient

The coordinate and its negative define unequal maps from the formal disk into the
punctured-negation quotient of the affine line, although they agree on all field-valued
points. The identity and negation pre-relation on the disk therefore gives a
set-theoretically invariant map that is not invariant.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-- The structure morphism `Spec (PowerSeries k) ⟶ Spec k`. -/
def formalDiskHom (k : Type u) [Field k] :
    Spec (CommRingCat.of (PowerSeries k)) ⟶ (Spec (.of k)) :=
  Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k))

/-- The formal disk `Y = Spec (PowerSeries k)` as a scheme over `Spec k`. -/
def formalDisk (k : Type u) [Field k] : Over (Spec (.of k)) :=
  Over.mk (formalDiskHom k)

/-- The global coordinate section of `Spec (PowerSeries k)`, the image of
`PowerSeries.X`. -/
def formalDiskCoord (k : Type u) [Field k] : Γ((formalDisk k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv PowerSeries.X

/-- The map from the formal disk to the affine line over `Spec k` induced by its coordinate. -/
def toCover (k : Type u) [Field k] : formalDisk k ⟶ cover k :=
  Over.homMk
    (AffineSpace.homOfVector (formalDisk k).hom
      (fun _ : ULift.{u} (Fin 1) ↦ formalDiskCoord k))
    (AffineSpace.homOfVector_over (formalDisk k).hom
      (fun _ : ULift.{u} (Fin 1) ↦ formalDiskCoord k))

/-- The scheme endomorphism of `Spec (PowerSeries k)` sending a series `f(X)` to
`f(-X)`. -/
def formalDiskNegHom (k : Type u) [Field k] :
    (formalDisk k).left ⟶ (formalDisk k).left :=
  Spec.map (CommRingCat.ofHom (PowerSeries.evalNegHom : PowerSeries k →+* PowerSeries k))

end AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
