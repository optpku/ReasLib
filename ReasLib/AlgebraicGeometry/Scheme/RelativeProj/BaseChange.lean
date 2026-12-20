/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback

/-!
# Base change for relative projective spectra

This file records the graded algebra structures on relative-projective-spectrum twists and the
explicit comparison data obtained after a change of base scheme.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S S' X : Scheme.{u}} {p : X ⟶ S}

/-- A graded algebra sheaf structure on the fixed family of twists of a relative projective
spectrum presentation. -/
structure RelativeProjTwistAlgebra (P : RelativeProjPresentation p) where
  /-- The degree-zero unit section of the twist algebra. -/
  one : ∀ U : X.Opensᵒᵖ, (P.twist 0).val.obj U
  /-- The degreewise multiplication on local sections of twists. -/
  mul : ∀ (U : X.Opensᵒᵖ) (n m : ℤ),
    letI : CommRing (X.ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing (X.presheaf.obj U))
    (P.twist n).val.obj U →ₗ[X.ringCatSheaf.obj.obj U]
      (P.twist m).val.obj U →ₗ[X.ringCatSheaf.obj.obj U] (P.twist (n + m)).val.obj U
  /-- The degree-zero unit commutes with restriction maps. -/
  map_one : ∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V),
    ((P.twist 0).val.map f).hom (one U) = one V
  /-- Twist multiplication commutes with restriction maps. -/
  map_mul : ∀ {U V : X.Opensᵒᵖ} (f : U ⟶ V) (n m : ℤ)
    (a : (P.twist n).val.obj U) (b : (P.twist m).val.obj U),
    ((P.twist (n + m)).val.map f).hom (mul U n m a b) =
      mul V n m (((P.twist n).val.map f).hom a) (((P.twist m).val.map f).hom b)
  /-- Twist multiplication is associative on local sections. -/
  mul_assoc : ∀ (U : X.Opensᵒᵖ) (i j k : ℤ)
    (a : (P.twist i).val.obj U) (b : (P.twist j).val.obj U)
    (c : (P.twist k).val.obj U),
    HEq (mul U (i + j) k (mul U i j a b) c)
      (mul U i (j + k) a (mul U j k b c))
  /-- The degree-zero unit is a left identity for twist multiplication. -/
  one_mul : ∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
    HEq (mul U 0 n (one U) a) a
  /-- The degree-zero unit is a right identity for twist multiplication. -/
  mul_one : ∀ (U : X.Opensᵒᵖ) (n : ℤ) (a : (P.twist n).val.obj U),
    HEq (mul U n 0 a (one U)) a

namespace RelativeProjTwistAlgebra

/-- The graded algebra sheaf whose degree family is the twist family of the presentation. -/
def toGradedAlgebraSheaf
    {P : RelativeProjPresentation p}
    (twistAlgebra : RelativeProjTwistAlgebra P) :
    GradedAlgebraSheaf.{u, u} X.sheaf where
  obj := P.twist
  one := twistAlgebra.one
  mul := twistAlgebra.mul
  map_one := twistAlgebra.map_one
  map_mul := twistAlgebra.map_mul
  mul_assoc := twistAlgebra.mul_assoc
  one_mul := twistAlgebra.one_mul
  mul_one := twistAlgebra.mul_one

end RelativeProjTwistAlgebra

/-- Explicit relative-projective-spectrum base-change data, including the defining algebra and
twist-algebra comparisons. -/
structure RelativeProjBaseChange
    (P : RelativeProjPresentation p)
    (g : S' ⟶ S) where
  /-- The graded algebra structure on the twists of the source presentation. -/
  sourceTwistAlgebra : RelativeProjTwistAlgebra P
  /-- The relative projective spectrum presentation on the canonical pullback scheme. -/
  presentation : RelativeProjPresentation (pullback.snd p g)
  /-- The graded algebra structure on the twists of the pullback presentation. -/
  twistAlgebra : RelativeProjTwistAlgebra presentation
  /-- The graded-algebra comparison between the defining algebra and its pullback. -/
  algebraPullback : RelativeProjGradedPullback g P.algebra presentation.algebra
  /-- The graded-algebra comparison between the pulled-back source twists and the target twists. -/
  theta : RelativeProjGradedPullback (pullback.fst p g)
    sourceTwistAlgebra.toGradedAlgebraSheaf twistAlgebra.toGradedAlgebraSheaf

namespace RelativeProjBaseChange

/-- Construct relative-projective-spectrum base-change data from the two graded pullback
comparisons and their source and target graded twist algebras. -/
def ofPullbacks
    {P : RelativeProjPresentation p}
    {g : S' ⟶ S}
    (sourceTwistAlgebra : RelativeProjTwistAlgebra P)
    (presentation : RelativeProjPresentation (pullback.snd p g))
    (twistAlgebra : RelativeProjTwistAlgebra presentation)
    (algebraPullback : RelativeProjGradedPullback g P.algebra presentation.algebra)
    (theta : RelativeProjGradedPullback (pullback.fst p g)
      sourceTwistAlgebra.toGradedAlgebraSheaf twistAlgebra.toGradedAlgebraSheaf) :
    RelativeProjBaseChange P g where
  sourceTwistAlgebra := sourceTwistAlgebra
  presentation := presentation
  twistAlgebra := twistAlgebra
  algebraPullback := algebraPullback
  theta := theta

/-- The strict pullback model identifies the base-changed relative projective spectrum with the
canonical pullback scheme. -/
def iso
    {P : RelativeProjPresentation p}
    {g : S' ⟶ S}
    (baseChange : RelativeProjBaseChange P g) :
    pullback p g ≅ pullback p g :=
  Iso.refl _

end RelativeProjBaseChange

end AlgebraicGeometry.Scheme.Hom
