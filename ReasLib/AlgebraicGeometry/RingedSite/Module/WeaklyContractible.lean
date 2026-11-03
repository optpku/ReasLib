/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Modules on sites with enough weakly contractible objects

This leaf owns the ordinary-category consequences of testing module sheaves on weakly
contractible objects.  Derived truncation and Milnor consequences live in the corresponding
`Module.Derived.Limit` leaf.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe z u v w

namespace RingedSite.ModuleCat.WeaklyContractible

variable [UnivLE.{max u v, z}]

end RingedSite.ModuleCat.WeaklyContractible

end
