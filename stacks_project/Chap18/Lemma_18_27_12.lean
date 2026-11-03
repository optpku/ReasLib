/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation.FilteredColimit
import StacksCheckRecall

/-!
# Lemma 18.27.12

The source hypothesis is owned at the site level; the reusable module-sheaf API exposes both
functorial preservation and categorical finite presentability.
-/

@[expose] public section

/- Lemma 18.27.12 (0GN0), functor form: `coyoneda.obj (op F)` preserves filtered
colimits. -/

/- Lemma 18.27.12 (0GN0), canonical object form: `F` is finitely presentable. -/

/- Lemma 18.27.12 (0GN0), fixed-diagram form: the canonical Hom comparison is an
isomorphism. -/

#check @SheafOfModules.IsFinitePresentation.FilteredColimit.homComparison

#check @SheafOfModules.IsFinitePresentation.FilteredColimit.homComparisonInv

