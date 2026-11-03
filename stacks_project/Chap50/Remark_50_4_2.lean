/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DifferentialGradedAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward.CupProduct
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry.Scheme.DeRham
open AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
open RingedSite.Hom

-- Use the same coefficient-module derived category as the recalled cup-product owner.

/- Remark 50.4.2: a commutative square of schemes induces a canonical associative relative cup
product on the derived direct image of Ω^•_{X/S} in D(Y, q⁻¹𝒪_T). -/

