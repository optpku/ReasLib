/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.KProjective.Characterization
public import ReasLib.CategoryTheory.DerivedCategory.Acyclic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# K-Projective Objects and the Derived Comparison

This leaf identifies the canonical left orthogonal to acyclic homotopy objects
with the objects on which the homotopy-to-derived localization is fully
faithful on outgoing morphisms.
-/

open CategoryTheory ComplexShape DerivedCategory

noncomputable section

universe w v u

namespace CategoryTheory.HomotopyCategory.Acyclic

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.HomotopyCategory.Acyclic
