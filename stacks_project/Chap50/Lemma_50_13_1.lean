/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LerayHirsch
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSite.Hom RingedSite.Hom.DerivedAdjunction
open AlgebraicGeometry.Scheme.Modules.Kunneth
open scoped MonoidalCategory

universe u

/- Lemma 50.13.1: for a smooth proper morphism of schemes, relative de Rham classes
forming a basis on every residue-field fibre induce the Leray--Hirsch isomorphism. -/

