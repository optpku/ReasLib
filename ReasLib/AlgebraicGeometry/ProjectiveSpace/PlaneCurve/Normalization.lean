/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Objects
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.AffineChart
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span

/-!
# Normalized plane curves and their standard affine coordinates

The normalization of a projective plane hypersurface has a canonical morphism
to that hypersurface. Its standard affine coordinates identify the fraction
field of the affine equation with the function field of the normalization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- The plane curve `V₊(F)` as a scheme over `k`. -/
abbrev planeCurveOver {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d) :
    SchemeOverField k :=
  Over.mk (Hypersurface.hom 2 d F hF)

/-- `planeCurveOver d F hF` is the over-object of the structure morphism of `V₊(F)`. -/
theorem planeCurveOver_eq_mk {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d) :
    planeCurveOver d F hF = Over.mk (Hypersurface.hom 2 d F hF) := rfl

/-- The abstract curve corresponding to the function field of `V₊(F)` is the
normalization of `D` over `k`. -/
def abstractCurve {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] : SchemeOverField k :=
  SchemeOverField.normalization (planeCurveOver d F hF)

/-- `abstractCurve d F hF` is the normalization of `planeCurveOver d F hF`. -/
theorem abstractCurve_eq_normalization {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    abstractCurve d F hF = SchemeOverField.normalization (planeCurveOver d F hF) := rfl

/-- The canonical normalization morphism `C ⟶ D`. -/
def toVanishing {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    (abstractCurve d F hF).left ⟶ Hypersurface.scheme 2 d F hF :=
  (planeCurveOver d F hF).left.normalizationTo

/-- `toVanishing` is the canonical normalization morphism of `D`. -/
theorem toVanishing_eq_normalizationTo {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    toVanishing d F hF = (planeCurveOver d F hF).left.normalizationTo := rfl

/-- The standard affine chart `D₊(X 0)` on `P^2`. -/
abbrev planeStandardChart {k : Type u} [Field k] :
    (ProjectiveSpace.scheme k 2).Opens :=
  ProjectiveSpace.coordinateBasicOpen (R := k) 2 0

/-- `planeStandardChart` is the basic open `D₊(X 0)` in `P^2`. -/
theorem planeStandardChart_eq {k : Type u} [Field k] :
    planeStandardChart =
      (ProjectiveSpace.coordinateBasicOpen (R := k) 2 0 :
        (ProjectiveSpace.scheme k 2).Opens) := rfl

/-- The section `X (j.succ) / X 0` on `D₊(X 0) ⊂ P^2`. -/
def planeCoordinateSection {k : Type u} [Field k] (j : Fin 2) :
    Γ(ProjectiveSpace.scheme k 2, planeStandardChart) :=
  (ProjectiveSpace.coordinateBasicOpenIsoAway (R := k) 2 0).hom
    (ProjectiveSpace.coordinateRatio (R := k) 2 0 (Equiv.refl (Fin 2)) j)

/-- `planeCoordinateSection j` is the chart ratio `X (j.succ) / X 0`. -/
theorem planeCoordinateSection_eq {k : Type u} [Field k] (j : Fin 2) :
    planeCoordinateSection j =
      (ProjectiveSpace.coordinateBasicOpenIsoAway (R := k) 2 0).hom
        (ProjectiveSpace.coordinateRatio (R := k) 2 0 (Equiv.refl (Fin 2)) j) := rfl

/-- The inverse image on `C` of the standard affine chart `D₊(X 0)`. -/
def standardChartOpen {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    (abstractCurve d F hF).left.Opens :=
  toVanishing d F hF ⁻¹ᵁ (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart)

/-- `standardChartOpen` is the pullback of `D₊(X 0)` along `C ⟶ D ⟶ P^2`. -/
theorem standardChartOpen_eq {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    standardChartOpen d F hF =
      toVanishing d F hF ⁻¹ᵁ (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart) := rfl

/-- The pullback of `X (j.succ) / X 0` to the standard affine chart of `C`. -/
def standardChartSection {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] (j : Fin 2) :
    Γ((abstractCurve d F hF).left, standardChartOpen d F hF) :=
  ((toVanishing d F hF).app (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart)).hom
    (((Hypersurface.closedImmersion 2 d F hF).app planeStandardChart).hom (planeCoordinateSection j))

/-- `standardChartSection` is the successive pullback of `planeCoordinateSection`. -/
theorem standardChartSection_eq {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] (j : Fin 2) :
    standardChartSection d F hF j =
      ((toVanishing d F hF).app (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart)).hom
        (((Hypersurface.closedImmersion 2 d F hF).app planeStandardChart).hom
          (planeCoordinateSection j)) := rfl

/-- The generic residue-field leg in the construction of the absolute normalization. -/
def standardChartGenericPointLift {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    Spec ((planeCurveOver d F hF).left.residueField
      (genericPoint (planeCurveOver d F hF).left)) ⟶ (abstractCurve d F hF).left :=
  Limits.Sigma.ι
    (fun η : genericPoints (planeCurveOver d F hF).left =>
      Spec ((planeCurveOver d F hF).left.residueField η.1))
    ⟨genericPoint (planeCurveOver d F hF).left, by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _⟩ ≫
    (genericPointSpectrumCoproductTo (planeCurveOver d F hF).left).toNormalization

set_option backward.isDefEq.respectTransparency false in
/-- The generic residue-field leg lies over the original generic point. -/
@[reassoc] theorem standardChartGenericPointLift_toVanishing {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    standardChartGenericPointLift d F hF ≫ toVanishing d F hF =
      (planeCurveOver d F hF).left.fromSpecResidueField
        (genericPoint (planeCurveOver d F hF).left) := by
  dsimp only [standardChartGenericPointLift, toVanishing, Scheme.normalizationTo]
  rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
  exact genericPointSpectrumCoproductTo_ι _ _

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
