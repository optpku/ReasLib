/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Cech
import StacksCheckRecall

@[expose] public section

/- The Čech differential and augmentation are explicit reusable data built from the
localized-structure-module functor. -/
#check @SheafOfModules.Localization.Cech.differential
#check @SheafOfModules.Localization.Cech.augmentation

/- Lemma 18.30.1 (1): the augmented Čech complex of a chosen covering family is exact at its
middle term. -/

/- Lemma 18.30.1 (2): the Čech augmentation of a chosen covering family is an epimorphism. -/

/- The sieve-saturated versions are available when the site presentation is already a
Grothendieck topology. -/

