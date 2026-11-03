/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.FilteredColimit
import StacksCheckRecall

/-!
# Perfect complexes over filtered colimits

Lemma 15.75.18 (0BC7) has an object-descent clause and a filtered Hom-colimit clause. The
explicit stage, comparison, and Hom-diagram data are owned by ReasLib; this chapter file is the
source-facing recall surface.

@stack 0BC7
-/

@[expose] public section

open CategoryTheory

