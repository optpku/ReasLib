/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KInjective.DerivedProduct
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
import StacksCheckRecall

@[expose] public section

/-!
# Coproducts and products in a derived category

The source item is the Grothendieck specialization of the shape-generic derived coproduct API
and the K-injective derived product API.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u uJ

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{w} C] [IsGrothendieckAbelian.{uJ} C]
variable (J : Type uJ)

/- Lemma 19.13.4 (1): `D(C)` has coproducts of every prescribed shape. -/

/- Lemma 19.13.4 (2): a termwise coproduct of representative complexes realizes the
corresponding coproduct in `D(C)`. -/

/- Lemma 19.13.4 (3): `D(C)` has products of every prescribed shape. -/

/- Lemma 19.13.4 (4): a termwise product of K-injective complexes realizes the corresponding
product in `D(C)`. -/
variable (I : J → CochainComplex C ℤ) [∀ j, (I j).IsKInjective]

