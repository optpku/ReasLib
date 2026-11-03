/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Cohomology
public import ReasLib.CategoryTheory.Sites.Hypercovering.Presheaf.Refinement

/-!
# Refinements and homotopy-invariant hypercovering Cech cohomology

Raw refinements induce maps of Cech complexes.  Homotopic raw refinements induce equal maps only
after taking cohomology, so the cohomology diagram descends to the opposite of the hypercovering
homotopy category while the complex-level map deliberately remains in the raw category.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open AlgebraicTopology
open Limits
open Opposite
open scoped CategoryTheory.SemiRepresentableFamily

namespace Hypercovering

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasPullbacks C]
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {X : C}

namespace Cech

end Cech

end Hypercovering

end CategoryTheory
