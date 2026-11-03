/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Dimension
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology and finite cofinal covering systems

A finite cofinal Cech system makes module cohomology over every controlled object commute with
arbitrary coproducts.  The covering data are coefficient-independent; this leaf supplies the
ringed-site module specialization consumed by relative compactness results.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf.Cech.CofinalSystem

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleCohomology

variable  [UnivLE.{max u v, w}]

end RingedSite.Hom.ModuleCohomology

end
