/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.Generation.Generated
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Comparing Triangulated Generator Notions

Mathlib owns the canonical triangulated-envelope and classical/strong-generator
predicates. This leaf provides the reusable comparisons with weak generation
and the orthogonality criterion used to pass between the two presentations.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory

namespace ObjectProperty

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] [IsTriangulated C]

namespace triangEnvelope

end triangEnvelope

namespace Generated.Property

end Generated.Property

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace IsClassicalTriangulatedGenerator

end IsClassicalTriangulatedGenerator

namespace Generated.Stage

end Generated.Stage

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] [IsTriangulated C]

namespace Generated.Stage

end Generated.Stage

namespace IsClassicalTriangulatedGenerator

end IsClassicalTriangulatedGenerator

end

end ObjectProperty

end CategoryTheory
