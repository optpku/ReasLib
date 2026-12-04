/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.RingTheory.FittingIdeal.FinitePresentation

/-!
# Fitting ideal sheaves and finite presentation

This module brings together the construction of Fitting ideal sheaves from
affine section modules and the finite-type condition for ideal sheaves, which
asks for a finitely generated ideal on each affine open. It also re-exports
the ring-theoretic Fitting ideal API for finitely presented modules.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
