/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.RelativeEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FourierMukai.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant

/-!
# Smoothness and properness of Fourier–Mukai objects

For a Fourier–Mukai object over a scheme, this module registers smoothness
and properness of its structure morphism as typeclass instances. These
instances make the conditions stored in the object available to lemmas
about smooth and proper morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/-- The structure morphism of a Fourier–Mukai object is smooth. -/
instance FourierMukaiObject.instSmooth {S : Scheme.{u}} (X : FourierMukaiObject S) :
    Smooth X.hom :=
  X.smooth

/-- The structure morphism of a Fourier–Mukai object is proper. -/
instance FourierMukaiObject.instIsProper {S : Scheme.{u}} (X : FourierMukaiObject S) :
    IsProper X.hom :=
  X.proper

