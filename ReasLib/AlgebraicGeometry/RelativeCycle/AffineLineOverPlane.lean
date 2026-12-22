/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AffineSpace.AdditiveGroup
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.RelativeCycle.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers

/-!
# A non-equidimensional relative cycle on the affine line over the affine plane

Over an arbitrary field, the difference of the rational-point cycles with coordinates
`a / b` and `(a + b²) / b`, extended by zero where `b = 0`, is a relative
zero-cycle whose support closure contains the entire fibre over the origin.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Hom
open CyclesOnFibers
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineLineOverPlane

/-- The affine plane over a field, with coordinates `x` and `y`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 2); Spec (.of k))

/-- The affine line over the affine plane, with fibre coordinate `t`. -/
abbrev total (k : Type u) [Field k] : Scheme.{u} :=
  𝔸(ULift.{u} (Fin 1); base k)

/-- The canonical projection from the affine line to the affine plane. -/
abbrev hom (k : Type u) [Field k] : total k ⟶ base k :=
  total k ↘ base k

/-- The affine plane over a field is locally Noetherian. -/
instance instIsLocallyNoetherianBase (k : Type u) [Field k] :
    IsLocallyNoetherian (base k) :=
  LocallyOfFiniteType.isLocallyNoetherian (base k ↘ Spec (.of k))

/-- The origin `(0, 0)` of the affine plane, as the image of the closed point of
`Spec k` under the zero section. -/
def origin (k : Type u) [Field k] : base k :=
  (AffineSpace.zeroLeft (ULift.{u} (Fin 2)) (Spec (.of k)) :
      Spec (.of k) ⟶ base k)
    (IsLocalRing.closedPoint k)

/-- The standard `x`-coordinate on the affine plane. -/
def coordX (k : Type u) [Field k] : Γ(base k, ⊤) :=
  AffineSpace.coord (Spec (.of k)) (ULift.up (0 : Fin 2))

/-- The standard `y`-coordinate on the affine plane. -/
def coordY (k : Type u) [Field k] : Γ(base k, ⊤) :=
  AffineSpace.coord (Spec (.of k)) (ULift.up (1 : Fin 2))

/-- The image `a ∈ κ(s)` of the coordinate `x`. -/
def evalX (k : Type u) [Field k] (s : base k) : (base k).residueField s :=
  (base k).Γevaluation s (coordX k)

/-- The image `b ∈ κ(s)` of the coordinate `y`. -/
def evalY (k : Type u) [Field k] (s : base k) : (base k).residueField s :=
  (base k).Γevaluation s (coordY k)

/-- The affine-plane comparison with `Spec(k[x, y])`. -/
def baseSpecIso (k : Type u) [Field k] :
    base k ≅ Spec (.of (MvPolynomial (ULift.{u} (Fin 2)) k)) :=
  AffineSpace.SpecIso _ (.of k)

/-- The total-space comparison with the polynomial ring in one variable over
the global sections of the affine plane. -/
def totalSpecIso (k : Type u) [Field k] :
    total k ≅ Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) Γ(base k, ⊤))) :=
  AffineSpace.isoOfIsAffine _ (base k)

/-- The scheme-theoretic fibre is canonically the affine line over `Spec κ(s)`. -/
def fiberIso (k : Type u) [Field k] (s : base k) :
    𝔸(ULift.{u} (Fin 1); Spec ((base k).residueField s)) ≅ (hom k).fiber s :=
  (AffineSpace.isPullback_map ((base k).fromSpecResidueField s)).isoPullback

/-- The rational point of the affine line with the given coordinate. -/
def affineLinePoint (K : Type u) [Field K] (c : K) :
    𝔸(ULift.{u} (Fin 1); Spec (.of K)) :=
  (AffineSpace.homOfVector (𝟙 (Spec (.of K))) fun _ ↦
      (Scheme.ΓSpecIso (.of K)).inv c)
    (IsLocalRing.closedPoint K)

/-- The `κ(s)`-rational point of the fibre with coordinate `t = a / b`. -/
def pointP (k : Type u) [Field k] (s : base k) (h : evalY k s ≠ 0) :
    (hom k).fiber s :=
  (fiberIso k s).hom
    (affineLinePoint _ (evalX k s * (Units.mk0 (evalY k s) h).val⁻¹))

/-- The `κ(s)`-rational point of the fibre with coordinate
`t = (a + b²) / b`. -/
def pointQ (k : Type u) [Field k] (s : base k) (h : evalY k s ≠ 0) :
    (hom k).fiber s :=
  (fiberIso k s).hom
    (affineLinePoint _
      ((evalX k s + evalY k s ^ 2) * (Units.mk0 (evalY k s) h).val⁻¹))

end AlgebraicGeometry.AffineLineOverPlane
