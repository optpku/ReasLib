/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.CategoryTheory.Sites.Hypercovering.SheafDescent
import StacksCheckRecall

/-!
# Lemma 85.21.1

Let `C` be a site with fibre products and `X` an object of `C`. Let `a : U ⟶ X`
be a hypercovering of `X` in `C`. Then `a⁻¹ : Sh(C / X) ⥤ Sh((C / U)_total)` is
fully faithful with essential image the cartesian sheaves of sets,
`a⁻¹ : Ab(C / X) ⥤ Ab((C / U)_total)` is fully faithful with essential image the
cartesian sheaves of abelian groups, and in both cases `a_*` is a quasi-inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SemiRepresentableFamily
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type u} [Category.{v} C]
variable [HasPullbacks C]
variable (J : GrothendieckTopology C) (A : SimplicialObject.Augmented C)

variable [HasWeakSheafify (J.over A.right) (Type (max w u v))]

/- Lemma 85.21.1 (1): Augmentation inverse image is fully faithful with essential
image the cartesian sheaves of sets; direct image is its quasi-inverse. -/

variable [HasWeakSheafify (J.over A.right) AddCommGrpCat.{max w u v}]

/- Lemma 85.21.1 (2): Augmentation inverse image is fully faithful with essential
image the cartesian sheaves of abelian groups; direct image is its quasi-inverse. -/

end CategoryTheory.SimplicialObject.Augmented
