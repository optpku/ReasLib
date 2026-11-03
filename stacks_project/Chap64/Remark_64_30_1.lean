/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Etale.AbstractTrace

/-! # Observations on abstract trace formulas -/

public section
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open ProfiniteGrp ProfiniteGrp.ContinuousTrace
open scoped Ring
universe u v

/- Remark 64.30.1 (1). Projective curves admit the cohomological trace formula
without an additional q^n factor. -/

/- Remark 64.30.1 (2). Smooth geometrically irreducible étale K(π, 1) schemes
in the separated finite-type setting have q = card(k)^dim(X). -/

/- The curve specialization retains the geometric non-P¹ condition. -/

/- Remark 64.30.1 (3). At fixed q the conjugacy-class multiplicities are unique. -/

/- Remark 64.30.1 (4). The numerical operation replaces q by m*q and each
degree-d multiplicity by m^d times itself. The printed invariance assertion is
false: for Γ = hatZ with trivial kernel, q = 1, one degree-one class and no
higher classes, scaling by 2 gives left side 2 and right side 4 at n = 2
with trivial ZMod 5 coefficients. The true law has divisor-dependent weights. -/

