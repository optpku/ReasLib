/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Augmentation

/-!
# Lemma 85.16.1

Degree-zero localization defines a case-B augmentation. Its stage and total
morphisms of topoi identify with localization through their direct images and
the inverse-image mates under the displayed adjunctions.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/- Lemma 85.16.1 (1): degree-zero localization is an augmentation of the
simplicial localization site for the selected covers of the original site. -/

/- The augmentation compatibility holds for every pair of zero-simplex operators. -/

/- The stage presenting functor is the generic case-B stage composite. -/

/- Lemma 85.16.1 (2): the stage augmentation and localization morphisms
have canonically isomorphic direct images. -/

/- The inverse-image comparison is the mate under the geometric adjunctions. -/

/- Lemma 85.16.1 (3): the total augmentation and total localization morphisms
have canonically isomorphic direct images. -/

/- The total inverse-image comparison is the mate under the geometric adjunctions. -/

end CategoryTheory.SemiRepresentableFamily
