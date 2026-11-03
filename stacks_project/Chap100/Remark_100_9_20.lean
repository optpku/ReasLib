/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension.SourceLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.SourceLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.SourceLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.SourceLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.SourceLocus

/-!
# Unambiguous source opens

The five cases are relative dimension at most `d`, local quasi-finiteness,
unramifiedness, flatness, and étaleness. The first three assume local finite
type and commute with arbitrary base change: the empty condition on base
change means no restriction. The last two assume local finite presentation
and commute with flat, locally finite-presentation base change. In particular,
the largest flat source open then equals the pointwise flat locus.

The source omits verification of assumptions (1) and (2) of Lemma 100.9.18;
these assumptions still apply. Its references establish assumptions (3) and (4).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Remark 100.9.20. The largest source open for bounded relative dimension. -/

