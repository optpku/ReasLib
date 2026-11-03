/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.UpperResolution.Generators
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.17.10

The localized-generator object property and its upper-truncation resolution are canonical ReasLib
owners.  This chapter file is a recall surface only; it does not duplicate coproduct flattening,
epi-cover, or sequential-colimit arguments.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite

/- Lemma 21.17.10 (077J): the canonical object property of coproducts of localized structure
modules, together with its reusable closure and cover infrastructure. -/
@[stacks 077J "localized-generator coproduct property"] #check
  @localizedGeneratorCoproducts

/- Lemma 21.17.10 (077J): every module complex has an upper-truncation resolution by the
localized-generator property whose colimit comparison is a quasi-isomorphism. -/

