/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.Factorization
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat homotopy factorization on ringed spaces

This leaf specializes the ringed-site factorization interface to `𝒪_X`-module complexes.  The
intermediate complex and both comparison maps remain explicit, while termwise flatness is exposed
through the canonical `IsTermwiseFlat` predicate and its ringed-space bridge.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory HomologicalComplex
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex
