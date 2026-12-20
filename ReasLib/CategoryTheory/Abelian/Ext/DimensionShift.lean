/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Dimension shifting along a short exact sequence

The connecting maps of a short exact sequence become surjective when the middle term is
projective or injective, and become bijective between positive Ext degrees.  Both variance
directions are exposed symmetrically.  An actual `LinearEquiv` should only be added once its
inverse can be constructed without `sorryAx` entering non-Prop data.
@stack 0G3L
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

noncomputable section

universe w v u t

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type t} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] [HasExt.{w} C]
variable {S : ShortComplex C}

/-- The contravariant connecting map associated to a short exact sequence. -/
@[stacks 0G3L "contravariant Ext boundary map"]
noncomputable abbrev contravariantBoundary
    (hS : S.ShortExact) (Y : C) (n : ℕ) :
    Ext S.X₁ Y n →ₗ[R] Ext S.X₃ Y (n + 1) :=
  hS.extClass.precompOfLinear R Y (Nat.add_comm 1 n)

/-- The covariant connecting map associated to a short exact sequence. -/
@[stacks 0G3L "covariant Ext boundary map"]
noncomputable abbrev covariantBoundary
    (hS : S.ShortExact) (X : C) (n : ℕ) :
    Ext X S.X₃ n →ₗ[R] Ext X S.X₁ (n + 1) :=
  hS.extClass.postcompOfLinear R X rfl

end CategoryTheory.ShortComplex.ShortExact
