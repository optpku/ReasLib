/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import ReasLib.AlgebraicGeometry.WLocalHull.Diagram

/-!
# Affine limits of finite vanishing-pattern spectra

The spectrum of the canonical w-localization is the inverse limit of the
finite-stage spectra. The closed-stage spectra have an affine inverse limit
with a canonical morphism to the spectrum of the w-localization.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry CommRingCat
open Algebra.WLocalHull

noncomputable section

universe u

namespace AlgebraicGeometry.WLocal.Construction

variable (A : Type u) [CommRing A]

/-- The bundled ring of the canonical w-localization. -/
def ring : CommRingCat.{u} :=
  CommRingCat.of (Algebra.WLocalHull.wLocalization A)

end AlgebraicGeometry.WLocal.Construction
