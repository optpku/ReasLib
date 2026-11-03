/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Cohomology.Dimension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.QuasiCompact
public import ReasLib.CategoryTheory.Sites.WeaklyContractible.Consequences
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology over weakly contractible site objects

Weak contractibility supplies the vanishing part of the cohomological-dimension criterion, while
quasi-compactness supplies the degree-zero coproduct comparison.  The resulting predicates are
kept independent of any particular compactness theorem.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleCohomology

variable  [UnivLE.{max u v, w}]

end RingedSite.Hom.ModuleCohomology

end
