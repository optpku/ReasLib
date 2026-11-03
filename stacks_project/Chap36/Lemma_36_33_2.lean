/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Countability
public import stacks_project.Chap36.«36_3_5_1_DerivedQCoh»
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.DerivedCategory
open scoped DerivedExt

noncomputable section

universe u

/- Lemma 36.33.2 (1): if every cohomology sheaf of `K : D_QCoh(𝒪_X)` has
countable sections on affine opens, then the hypercohomology of `K ⊗ᴸ E` on any
quasi-compact open is countable for every perfect `E`. -/

/- Lemma 36.33.2 (2): under the same affine-section countability hypothesis,
the degree-`i` Ext group from a perfect object restricted to a quasi-compact open
to the restriction of `K` is countable. -/

