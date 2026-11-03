/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicStarBaseChange
import StacksCheckRecall

/-!
# Base change of local tests of morphisms of locally adic-star formal algebraic spaces

Completed base-change stability of a local adic-star ring morphism property
transfers to the equivalent affine étale tests on formal algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing
open AlgebraicGeometry.IsLocallyAdicStar

universe u v

/- Remark 87.21.8 (Variant for adic-star): a local property of morphisms of
WAdm^{adic*} stable under completed base change induces local tests preserved
by pullback of locally adic-star formal algebraic spaces. -/

