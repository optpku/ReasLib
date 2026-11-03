/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction.Stein
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Scheme.Hom.FiniteType (QuasiFiniteAt)
open scoped AlgebraicGeometry

universe u

/- Lemma 54.16.4: if a proper morphism from a Noetherian scheme maps an exceptional curve of
the first kind to one point and is quasi-finite away from that curve, then the first map in its
canonical Stein factorization is a contraction whose center lies over that point. -/

