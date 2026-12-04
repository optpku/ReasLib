/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.CohomologyIn.K0

/-!
# Coherent and derived Grothendieck groups

This module re-exports the Grothendieck group of coherent sheaves, the closure
properties of coherent modules on ringed sites, and the derived category of
modules on a scheme. It also exports the Grothendieck group framework for
bounded complexes whose cohomology objects belong to a weak Serre class.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.Bounded.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

end AlgebraicGeometry.Scheme.K0'
