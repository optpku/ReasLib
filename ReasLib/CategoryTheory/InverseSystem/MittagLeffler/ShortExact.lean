/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.EventualZero
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Shift
public import ReasLib.CategoryTheory.InverseSystem.ShortExact
public import ReasLib.CategoryTheory.InverseSystem.TailDecomposition
public import ReasLib.CategoryTheory.Subobject.Image

/-!
# Mittag-Leffler Conditions in Short Exact Inverse-System Rows

This leaf gives the stable-image comparison theorems for the first two terms of a short exact
sequence of sequential inverse systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace MittagLeffler

namespace Right

end Right

end MittagLeffler

end CategoryTheory.ShortComplex.ShortExact

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [Category.{v} A]

namespace IsMittagLeffler

end IsMittagLeffler

end CategoryTheory.SequentialInverseSystem
