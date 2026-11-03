/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Cotangent
import StacksCheckRecall

@[expose] public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening AlgebraicGeometry.RingedSpace.Thickening.Solution
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback

universe u

/- Lemma 92.21.1 In the first-order deformation problem, the canonical Ext² obstruction
vanishes exactly when a solution exists; solution classes form a torsor under Ext¹,
and compatible automorphisms are canonically identified with Ext⁰. -/

