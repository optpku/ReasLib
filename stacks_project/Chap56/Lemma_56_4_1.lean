/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Category.ModuleCat.FilteredColimitExtension
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

/- Lemma 56.4.1: a functor from finitely presented `A`-modules to finitely presented
`B`-modules extends to all `A`-modules as a functor to all `B`-modules, preserving
filtered colimits, uniquely up to the unique natural isomorphism compatible with
restriction. -/

