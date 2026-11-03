/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.SheafDescent

/-!
# Hypercovering descent on a slice site

Augmentation inverse image identifies sheaves on the slice with cartesian sheaves
on the total site, with augmentation direct image as quasi-inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SemiRepresentableFamily
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [HasPullbacks C]
variable (J : GrothendieckTopology C) (X : C) 
variable [HasWeakSheafify (J.over X) (Type (max w u v))]

/- Lemma 85.19.1 (1): Augmentation inverse image is fully faithful with essential
image the cartesian sheaves of sets; direct image is its quasi-inverse. -/

variable [HasWeakSheafify (J.over X) AddCommGrpCat.{max w u v}]

/- Lemma 85.19.1 (2): Augmentation inverse image is fully faithful with essential
image the cartesian sheaves of abelian groups; direct image is its quasi-inverse. -/

end CategoryTheory.Hypercovering
