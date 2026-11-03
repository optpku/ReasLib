/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve.GlobalGeneration
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
open Scheme.Modules
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 53.6.7: in Situation 53.6.2, if `L` is a relatively very ample
invertible module of degree at least two, then `curveDualizingModule X.hom ⊗ L`
is globally generated. -/

