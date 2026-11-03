/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.FlatCokernel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.OpensRingedSite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat boundary cokernels on ringed spaces

The lower Tor-amplitude bound is the mathematical input controlling the boundary cokernel.  The
interval theorem is retained as the source-facing bridge for Lemma 20.48.2.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.FlatCokernel

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.FlatCokernel
