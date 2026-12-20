/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Points
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.RingTheory.Pullback.Surjective

/-!
# Coefficient rings for finite extension curves

For a field extension `k → k'`, the pullback ring `k ×_{k'} k'[x]`
uses evaluation at zero on the polynomial ring. Its polynomial subring
description consists of polynomials whose constant coefficient lies in the
image of `k`. The module also defines the kernel of the projection to `k`
and the structure map of the polynomial chart to `Spec k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteExtensionCurve

/-- The pullback situation presenting the coefficient ring of a finite extension curve. -/
def pullbackSituation (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    SurjectiveRingPullbackSituation k k' (Polynomial k') :=
  SurjectiveRingPullbackSituation.ofSurjective (algebraMap k k')
    (Polynomial.evalRingHom (0 : k')) (Polynomial.eval_surjective (0 : k'))

/-- The polynomial subring whose constant coefficient lies in the ground-field image. -/
def coefficientSubring (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Subring (Polynomial k') :=
  Subring.comap (Polynomial.evalRingHom (0 : k')) (RingHom.range (algebraMap k k'))

/-- The canonical pullback ring `k ×_{k'} k'[x]` for the coefficient-ring construction. -/
abbrev coefficientRing (k k' : Type u) [Field k] [Field k'] [Algebra k k'] : Type u :=
  (pullbackSituation k k').Bprime

/-- The polynomial coordinate `y` on the second affine chart. -/
def y (k' : Type u) [Field k'] : Polynomial k' := Polynomial.X

/-- The distinguished ideal, given by the kernel of the projection to `k`. -/
def distinguishedIdeal (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Ideal (coefficientRing k k') :=
  RingHom.ker (pullbackSituation k k').bprimeToB

/-- The affine chart map from the polynomial ring to the ground-field spectrum. -/
def polynomialChartBase (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Spec (CommRingCat.of (Polynomial k')) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom
    ((Polynomial.C : k' →+* Polynomial k').comp (algebraMap k k')))

end AlgebraicGeometry.FiniteExtensionCurve

end
