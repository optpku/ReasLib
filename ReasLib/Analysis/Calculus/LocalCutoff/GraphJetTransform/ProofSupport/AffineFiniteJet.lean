/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.ContDiff
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.Continuity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Tactic.FunProp

/-!
# Finite Taylor jet calculus for affine graph transforms

This module re-exports continuity and continuous differentiability results
for finite Taylor jet coefficients, including regularity of composed jets.
It also exposes Mathlib's calculus for continuously polynomial maps and
the `fun_prop` tactic.
-/
