/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.LargeTypeSheafification
public import ReasLib.CategoryTheory.Sites.TypeSheafification.ULift
public import StacksCheckRecall.CommandCrossRef

/-!
# Type-local-bijectivity recall

The former Chapter 7 proof layer duplicated the canonical Type-valued
sheafification and universe-lift APIs.  Those APIs now live in ReasLib; this
legacy module intentionally introduces no competing declarations.
-/

@[expose] public section

