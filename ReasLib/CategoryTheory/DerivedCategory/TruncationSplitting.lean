/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import ReasLib.CategoryTheory.DerivedCategory.Ext

@[expose] public section

/-!
# Splitting Bounded Derived Objects by Cohomology

This module owns the intrinsic family of shifted cohomology objects of a derived object and the
finite-biproduct decompositions obtained when higher extension groups between distinct
cohomological degrees vanish.  The bounded interval is part of the realization theorem, not of
the underlying family.
-/

universe w' w v u

namespace DerivedCategory

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Limits
open DerivedCategory.TStructure
open scoped DerivedExt

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
  [HasDerivedCategory.{w'} 𝒜] [HasExt.{w} 𝒜]

namespace ShiftedCohomology

/-- Stacks 0GM4: the intrinsic degree-indexed family `i ↦ H⁽i⁾(K)[-i]` associated to a derived
object. -/
@[stacks 0GM4]
noncomputable abbrev family (K : DerivedCategory 𝒜) :
    ℤ → DerivedCategory 𝒜 :=
  fun i ↦ (singleFunctor 𝒜 i).obj ((homologyFunctor 𝒜 i).obj K)

/-- Stacks 0GM4: the restriction of `family` to the finite integer interval `[a, b]`.
-/
@[stacks 0GM4]
noncomputable abbrev on (K : DerivedCategory 𝒜) (a b : ℤ) :
    Finset.Icc a b → DerivedCategory 𝒜 :=
  fun i ↦ family 𝒜 K i

namespace Split

end Split

end ShiftedCohomology

end DerivedCategory
