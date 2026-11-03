/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth.TorsionFree
public import ReasLib.RingTheory.PowerSeries.Depth
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v

open IsLocalRing
open scoped ENat

/- Exercise 111.12.3 (1): for a local Noetherian domain with nonzero maximal
ideal, a finite torsion-free module has depth at least one. The retained
nonzero-maximal-ideal condition excludes the field counterexample omitted by the
prose. -/

/- Exercise 111.12.3 (2): the self-module of a one-variable power-series ring
over a field has depth exactly one. -/

