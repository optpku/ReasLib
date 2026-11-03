/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective models of bounded-above derived objects

In an abelian category with enough projectives, a cohomologically bounded-above derived object has
a bounded-above termwise-projective representative.  The existential model is the reusable bridge
between t-structure bounds and `CochainComplex.ProjectiveMinus` computations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory.IsLE

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{w} C]
variable {K : DerivedCategory C}

end CategoryTheory.DerivedCategory.IsLE

end
