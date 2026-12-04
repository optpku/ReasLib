/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegOneToNegThreeQuarters
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegThreeQuartersToNegHalf
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.NegHalfToZero
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.ZeroToHalf
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.HalfToThreeQuarters
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.ThreeQuartersToSevenEighths
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalBernstein.SevenEighthsToOne

/-!
# Bernstein certificates for the diagonal polynomial

This module collects the seven interval certificates for the diagonal test
polynomial in the ADMM lower certificate. The exported modules give exact
Bernstein coefficient checks and strict positivity on closed subintervals
that cover $[-1,1]$.
-/
