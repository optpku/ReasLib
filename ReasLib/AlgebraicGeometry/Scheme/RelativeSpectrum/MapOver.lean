/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.Basic
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Sections
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Construction

/-!
# Relative-spectrum morphisms over a scheme morphism

A map `A → f_*B` supplies ring maps into each inverse-image open of the concrete
spectrum of B. Applying the actual Γ–Spec map locally and gluing across the
pulled-back affine cover constructs the resulting scheme morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S T : Scheme.{u}} {A : S.QcAlgebraUnder} {B : T.QcAlgebraUnder}

/-- Push forward an algebra's given structure map along the specified base morphism. -/
def qcAlgebraPushforwardTarget (f : T ⟶ S) (B : T.QcAlgebraUnder) :
    Under S.sheaf :=
  Under.mk
    (Hom.commRingSheafPushforwardMap f.toShHom ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.toShHom.hom.base).map B.obj.hom)

end AlgebraicGeometry.Scheme
