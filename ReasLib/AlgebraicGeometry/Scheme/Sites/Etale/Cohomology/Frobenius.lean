/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.ZMod.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Absolute
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Finite.ArithmeticFrobenius
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.PullbackIso
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Frobenius.FiniteField

/-!
# Frobenius and étale cohomology over finite fields

This module collects absolute Frobenius for schemes, arithmetic Frobenius for
finite fields, and Frobenius on the étale site. It re-exports geometric étale
cohomology and the sheaf pullback comparisons used to study Frobenius on
cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

open AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]

end AlgebraicGeometry.SchemeOverField
