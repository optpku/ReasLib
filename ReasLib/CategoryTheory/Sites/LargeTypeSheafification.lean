/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
public import Mathlib.CategoryTheory.UnivLE
public import Mathlib.Logic.Small.Basic

/-!
# Large-universe Type-valued sheafification

This leaf owns the Type-valued `Plus` and weak-sheafification facts whose
target universe must be enlarged to contain the site.  The smaller-universe
interface lives in `Sites.TypeSheafification`; the statements here retain the
explicit concrete `Plus` hypotheses needed before a sheafification structure
has been chosen.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.GrothendieckTopology

end CategoryTheory.GrothendieckTopology
