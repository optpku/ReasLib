/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton.Evaluation
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exact sequence imports for Newton polynomials

This module brings the Newton polynomial evaluation interface for Chern
classes into scope alongside Mathlib's short exact complex API. These
imports provide the setting for comparing Newton polynomials evaluated on
the terms of a short exact sequence.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernPolynomial.Newton

end AlgebraicGeometry.ChernPolynomial.Newton
