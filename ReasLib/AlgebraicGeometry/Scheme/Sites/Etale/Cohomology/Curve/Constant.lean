/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Extension
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.ZMod
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Constant coefficients in the étale cohomology of curves

This module re-exports constant abelian sheaves of integers modulo a natural
number and the smoothness condition for scheme morphisms. It also exports
predicates expressing vanishing and finiteness of global étale cohomology in
the curve setting.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.CurveCohomology

noncomputable section

universe u

