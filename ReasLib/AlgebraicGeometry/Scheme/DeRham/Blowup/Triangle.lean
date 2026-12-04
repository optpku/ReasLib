/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.RelativeForms
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition.Canonical
public import Mathlib.Algebra.Homology.CommSq

/-!
# Imports for the de Rham blowup triangle

This module brings together the relative differential form comparisons for blowups,
the imports used for pullback in de Rham cohomology, and the canonical composition
comparison for derived pushforwards on ringed sites. It also re-exports Mathlib's
commutative squares of complexes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham.Cohomology

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup.DeRham

variable {S X X' : Scheme.{u}}

section Maps

variable (f : X ⟶ S) (I : X.IdealSheafData) (b : X' ⟶ X) 

end Maps

end AlgebraicGeometry.IsBlowup.DeRham
