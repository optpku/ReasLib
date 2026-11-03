/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.WeaklyContractible
public import ReasLib.CategoryTheory.Sites.Cohomology.Exact
public import ReasLib.CategoryTheory.Sites.Torsor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Consequences of weak contractibility

This leaf collects the reusable consequences of a weakly contractible object.  The defining
section-surjectivity class remains in `WeaklyContractible`; exactness, cohomology vanishing, and
torsor sections are separate bridges so downstream developments can import only this API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.IsWeaklyContractible

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}

end CategoryTheory.GrothendieckTopology.IsWeaklyContractible
