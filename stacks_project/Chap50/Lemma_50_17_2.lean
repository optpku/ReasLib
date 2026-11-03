/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Blowup.Triangle
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham.Cohomology
open AlgebraicGeometry.IsBlowup
open AlgebraicGeometry.IsBlowup.DeRham
open RingedSite.Hom.DerivedAdjunction

universe u

variable {S X X' : Scheme.{u}} (f : X ⟶ S) (I : X.IdealSheafData) (b : X' ⟶ X)

variable

  [Smooth f] [Smooth (I.subschemeι ≫ f)]

/- Lemma 50.17.2 -/

