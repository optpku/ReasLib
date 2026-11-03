/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.Product
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

universe u

/- Lemma 92.18.7. For homomorphisms A → B and A → B' of ring sheaves on a site, the
canonical comparison L(B × B' / A) → L(B/A) ⊕ L(B'/A) is an isomorphism in D(B × B'). -/

