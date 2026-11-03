/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.Basic
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Target-locality of local complete-intersection ring maps

This leaf owns the principal-open descent API for the intrinsic
`RingHom.IsLocalCompleteIntersection` predicate.  The source-facing chapter only recalls these
declarations; no chapter module is needed by downstream users.

@stack 07D1
-/

namespace RingHom

namespace IsLocalCompleteIntersection

end IsLocalCompleteIntersection

end RingHom
