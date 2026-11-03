/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.IndexedSite.CardinalRank
public import ReasLib.CategoryTheory.Sites.Precoverage.Cardinality
public import ReasLib.CategoryTheory.Sites.Precoverage.Combinatorial
import StacksCheckRecall

@[expose] public section

universe u v w

open CategoryTheory
open CategoryTheory.SetIndexedFamily

/- 000X::statement_repair::1
Lemma 3.11.1. A set of covering families in an indexed site is contained in a
cardinal- and limit-ordinal-bounded subsite, and every ambient covering is
combinatorially equivalent to one in that subsite.
-/

