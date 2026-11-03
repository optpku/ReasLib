/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Derived.Sections.MayerVietoris
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.26.3

The reusable owner is
`CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris`.  This chapter file keeps
the Stacks label as a recall surface and does not duplicate the derived-section construction.
-/

open CategoryTheory
open CategoryTheory.GrothendieckTopology.Derived.Sections.MayerVietoris

/- Lemma 21.26.3 (0EVY): a sheafified-representable pushout with a monomorphic overlap gives a
functorial distinguished Mayer--Vietoris triangle of derived sections. -/

#check @restriction
#check @restrictionToDerived

end
