/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc

/-!
# Frobenius counterexample for fpqc descent of differentials

The p-power map between affine lines over the prime field gives a concrete fpqc family on which
relative differential sections fail the equalizer condition.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

/-- The target affine line `U = Spec (ZMod p)[u]`. -/
def affineLineU (p : ℕ) : Scheme :=
  Spec (CommRingCat.of (Polynomial (ZMod p)))

/-- The source affine line `V = Spec (ZMod p)[v]`. -/
def affineLineV (p : ℕ) : Scheme :=
  Spec (CommRingCat.of (Polynomial (ZMod p)))

/-- The structure map `U ⟶ Spec (ZMod p)`. -/
def affineLineUProjection (p : ℕ) :
    affineLineU p ⟶ Spec (CommRingCat.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))

/-- The structure map `V ⟶ Spec (ZMod p)`. -/
def affineLineVProjection (p : ℕ) :
    affineLineV p ⟶ Spec (CommRingCat.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (Polynomial (ZMod p))))

/-- The polynomial ring map sending the coordinate `X` to `X ^ p`. -/
def frobeniusPolynomialMap (p : ℕ) :
    Polynomial (ZMod p) →+* Polynomial (ZMod p) :=
  Polynomial.eval₂RingHom (Polynomial.C : ZMod p →+* Polynomial (ZMod p))
    (Polynomial.X ^ p)

/-- The affine-line scheme morphism induced by `X ↦ X ^ p`. -/
def frobeniusAffineLineSchemeMap (p : ℕ) :
    affineLineV p ⟶ affineLineU p :=
  Spec.map (CommRingCat.ofHom (frobeniusPolynomialMap p))

end AlgebraicGeometry.Scheme.RelativeDifferentials
