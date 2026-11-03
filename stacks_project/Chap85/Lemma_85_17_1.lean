/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import Mathlib.Algebra.Category.Grp.Basic
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.SheafDescent

/-!
# Lemma 85.17.1

Let `C` be a site with equalizers and fibre products, and let `K` be a hypercovering.
Then `a⁻¹ : Sh(C) ⥤ Sh((C / K)_total)` is fully faithful with essential image the cartesian
sheaves of sets, `a⁻¹ : Ab(C) ⥤ Ab((C / K)_total)` is fully faithful with essential image
the cartesian sheaves of abelian groups, and in both cases `a_*` is a quasi-inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasEqualizers C] [HasPullbacks C]

variable [HasWeakSheafify J (Type (max w u v))]

/- Lemma 85.17.1 (1): Augmentation inverse image identifies sheaves of sets on the site
with Cartesian sheaves of sets on its hypercovering total site, with direct image as quasi-inverse. -/

variable [HasWeakSheafify J AddCommGrpCat.{max w u v}]

/- Lemma 85.17.1 (2): Augmentation inverse image identifies sheaves of abelian groups on the site
with Cartesian sheaves of abelian groups on its hypercovering total site, with direct image as quasi-inverse. -/

end CategoryTheory.SemiRepresentableFamily
