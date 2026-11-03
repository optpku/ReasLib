/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AdequateCategory
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

/- Definition 46.5.7: the category of adequate `𝒪`-modules on `(Sch / S)_τ` is the full
subcategory `SheafOfModules.Adeq`; when the topology is suppressed, it is denoted `Adeq(S)`. -/

