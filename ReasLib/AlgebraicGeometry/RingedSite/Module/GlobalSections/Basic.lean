/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-valued global sections on ringed sites

This module constructs the global-sections ring of an arbitrary ringed site and the corresponding
module-valued global-sections functor.  Derived global sections are kept in the sibling
`Derived` module.
-/

@[expose] public section

-- Exposed concrete functors use private Prop-valued law certificates.
set_option backward.privateInPublic true

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom

end RingedSite.Hom
