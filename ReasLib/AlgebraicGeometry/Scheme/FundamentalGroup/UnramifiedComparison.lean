/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisFiber
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.UnramifiedExtension
public import ReasLib.CategoryTheory.Galois.Functoriality

/-!
# Geometric generic points for the unramified comparison

For an integral scheme `X`, this module constructs the canonical morphism
`Spec k(X) ⟶ X`. A geometric point over the generic point gives its source
field a `k(X)`-algebra structure via the generic residue field, and hence
defines a geometric point of `Spec k(X)`. The module also chooses an
extension of the function-field embedding to the separable closure,
giving the source field an algebra structure over that closure.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.FunctionFieldExtension
open AlgebraicGeometry.Scheme.FieldValuedPoint
open AlgebraicGeometry.Scheme.GeometricPoint
open InfiniteGalois

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- The function-field algebra on the source field of a geometric point lying over
`genericPoint X`, assembled from the generic-point residue map, the residue-field
congruence along the image, and the residue-field embedding of the geometric point. -/
@[reducible] def functionFieldAlgebra_of_genericAlgebraicPoint {X : Scheme.{u}} [IsIntegral X]
    (ηbar : GeometricPoint X)
    (h_gen : ηbar.toFieldValuedPoint.image = genericPoint X) :
    Algebra X.functionField ηbar.K :=
  (X.residue (genericPoint X) ≫ (X.residueFieldCongr h_gen.symm).hom ≫
      ηbar.toFieldValuedPoint.residueFieldHom).hom.toAlgebra

/-- The canonical morphism `Spec k(X) ⟶ X` from the spectrum of the function field. -/
def fromSpecFunctionField (X : Scheme.{u}) [IsIntegral X] :
    Spec (.of X.functionField) ⟶ X :=
  X.fromSpecStalk (genericPoint X)

/-- The geometric point of `Spec k(X)` with source field `ηbar.K` associated to an
algebraic geometric point of `X` lying over the generic point. -/
def specFunctionFieldGeometricPoint {X : Scheme.{u}} [IsIntegral X]
    (ηbar : GeometricPoint X)
    (h_gen : ηbar.toFieldValuedPoint.image = genericPoint X) :
    GeometricPoint (Spec (.of X.functionField)) :=
  -- Local instance justification (noncanonical choice): the residue algebra on ηbar.K is this geometric generic point's algebra, not AlgebraicClosure k(X).
  letI := functionFieldAlgebra_of_genericAlgebraicPoint ηbar h_gen
  @specFieldGeometricPoint X.functionField ηbar.K _ _ _ ηbar.isAlgClosed

/-- The algebra structure on `ηbar.K` over `SeparableClosure k(X)` obtained by lifting the
function-field embedding into this algebraic closure. -/
@[reducible] def separableClosureAlgebra_of_genericAlgebraicPoint {X : Scheme.{u}} [IsIntegral X]
    (ηbar : GeometricPoint X)
    (h_gen : ηbar.toFieldValuedPoint.image = genericPoint X) :
    Algebra (SeparableClosure X.functionField) ηbar.K :=
  -- Local instance justification (noncanonical choice): IsSepClosed.lift extends this geometric generic point's residue algebra on ηbar.K, not AlgebraicClosure k(X).
  letI := functionFieldAlgebra_of_genericAlgebraicPoint ηbar h_gen
  (@IsSepClosed.lift X.functionField (SeparableClosure X.functionField) ηbar.K
      _ _ _ _ _ (@IsSepClosed.of_isAlgClosed ηbar.K _ ηbar.isAlgClosed) _).toRingHom.toAlgebra

namespace FunctionFieldExtension

end FunctionFieldExtension

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.FunctionFieldExtension

end AlgebraicGeometry.Scheme.FunctionFieldExtension

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
