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
