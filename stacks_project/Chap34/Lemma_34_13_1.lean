/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Zariski
import StacksCheckRecall

/-!
# Lemma 34.13.1

Compatibility facade for the reusable Zariski-extension interface on full
subcategories of schemes over a base.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

universe u

/- Lemma 34.13.1: the affine-open, finite-presentation, Zariski-sheaf, and
directed-affine-limit conditions on a full subcategory of `Sch/S` yield a
unique Zariski-sheaf extension to all of `Sch/S`. -/

