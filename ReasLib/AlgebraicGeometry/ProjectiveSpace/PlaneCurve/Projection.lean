/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface.Cohomology
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Chart
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.RingTheory.Catenary.Basic
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RamificationIndex

/-!
# Coordinate projection of plane curves

Projection from the concrete point `(0 : 0 : 1)` is induced by the first two
homogeneous coordinates. For a smooth plane curve avoiding this point, its degree
is the degree of the defining equation, and its ramification is described by the
polar derivative with respect to the third coordinate.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- The standard affine chart `D₊(X_2)` on `P^2_k`. -/
abbrev infinityChart (k : Type u) [Field k] : (ProjectiveSpace.scheme k 2).affineOpens :=
  ProjectiveSpace.coordinateBasicOpen 2 (2 : Fin 3)

/-- The standard chart `D₊(X_2)` as an open subset of `P^2_k`. -/
abbrev infinityChartOpen (k : Type u) [Field k] : (ProjectiveSpace.scheme k 2).Opens :=
  infinityChart k

/-- The section of `P^2_k` induced by the origin of the standard `D₊(X_2)` chart. -/
def centerSection (k : Type u) [Field k] :
    Spec (CommRingCat.of k) ⟶ ProjectiveSpace.scheme k 2 :=
  AffineSpace.homOfVector (𝟙 _) (fun _ : ULift.{u} (Fin 2) ↦ 0) ≫
    (ProjectiveSpace.CoordinateChart.iso 2 (2 : Fin 3) :
        (infinityChartOpen k).toScheme ≅
          𝔸(ULift.{u} (Fin 2); Spec (CommRingCat.of k))).inv ≫
      (infinityChartOpen k).ι

/-- The point `P = (0 : 0 : 1)` of `P^2_k`, as the image of the closed point of `Spec k`
under `centerSection k`. -/
def centerPoint (k : Type u) [Field k] : ProjectiveSpace.scheme k 2 :=
  (centerSection k).base (IsLocalRing.closedPoint k)

/-- `centerPoint k` is the image of the closed point of `Spec k` under the `D₊(X_2)`-origin
section. -/
theorem centerPoint_spec (k : Type u) [Field k] :
    centerPoint k = (centerSection k).base (IsLocalRing.closedPoint k) := rfl

/-- The coordinate substitution sending the line variables to `X_0` and `X_1`. -/
def projectionCoordinates : Fin 2 → Fin 3 :=
  fun i ↦ i.castSucc

/-- The coordinate substitution of `projectionCoordinates` is `i ↦ i.castSucc`. -/
theorem projectionCoordinates_spec :
    projectionCoordinates = fun i : Fin 2 ↦ i.castSucc := rfl

/-- The ring homomorphism `k[Y_0, Y_1] → k[X_0, X_1, X_2] ⧸ (F)` renaming `Y_i` to the class
of `X_i`. -/
def projectionRingHom {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d) :
    MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 3) k ⧸ (Hypersurface.homogeneousIdeal 2 d F hF).toIdeal :=
  (Ideal.Quotient.mk (Hypersurface.homogeneousIdeal 2 d F hF).toIdeal).comp
    (MvPolynomial.rename projectionCoordinates).toRingHom

/-- A plane curve over `k` is an integral scheme. -/
instance instIsIntegral_scheme {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (Over.mk (Hypersurface.hom 2 d F hF))] :
    IsIntegral (Hypersurface.scheme 2 d F hF) :=
  inferInstanceAs (IsIntegral (Over.mk (Hypersurface.hom 2 d F hF)).left)

/-- The polar `∂F/∂X_2` of the plane equation `F`. -/
def ramificationEquation {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) : MvPolynomial (Fin 3) k :=
  MvPolynomial.pderiv (2 : Fin 3) F

/-- `ramificationEquation F` is the partial derivative of `F` with respect to `X_2`. -/
theorem ramificationEquation_spec {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) :
    ramificationEquation F = MvPolynomial.pderiv (2 : Fin 3) F := rfl

variable {k : Type u} [Field k] (d : ℕ) (F : MvPolynomial (Fin 3) k)
  (hF : F ∈ ProjectiveSpace.grading k 2 d)

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
