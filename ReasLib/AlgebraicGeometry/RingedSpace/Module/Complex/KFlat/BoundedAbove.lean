/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Flat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-above K-flat complexes on ringed spaces

@stack 06YD

The categorical criterion `HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove` is the
reusable owner.  These two declarations keep the
ringed-space surface source-friendly while exposing only the canonical boundedness and flatness
predicates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.CochainComplex.IsTermwiseFlat

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.CochainComplex.IsTermwiseFlat

end
