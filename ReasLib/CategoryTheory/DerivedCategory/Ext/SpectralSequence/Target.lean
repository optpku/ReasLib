/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Filtered
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Renumbering
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Bounded.FromZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Target Hyper-Ext Spectral Sequences

@stack 0G1Y
@stack 0AVH
@stack 0AVI

Target-side specializations of filtered extension spectral sequences to truncation and stupid
filtrations, including their canonical page-and-bidegree renumbering.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext.Target

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Truncation

end Truncation

namespace Cohomology

namespace IsSpectralSequence

end IsSpectralSequence

end Cohomology

namespace Stupid

end Stupid

end Derived

end CategoryTheory.DerivedCategory.Ext.Target
