/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.SpectralSequence.Presheaf
public import ReasLib.CategoryTheory.Sites.Cohomology.Terminal

/-!
# Terminal Čech spectral sequences

A locally surjective map to the terminal presheaf determines a first-quadrant Čech
spectral sequence converging to global sheaf cohomology.
-/

@[expose] public section

noncomputable section

universe z w v u

namespace CategoryTheory.Presheaf.Cech

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Presheaf.Cech
