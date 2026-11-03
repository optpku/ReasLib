/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.27.3

The vanishing statement is owned at the level of an arbitrary t-structure.
The boundary comparison and its single-degree specializations are owned by
the neutral derived-category Ext API.
-/

/- Lemma 13.27.3 (Stacks 06XS) (1): shifted morphisms vanish below the gap
between an upper and a lower derived t-structure bound. -/

/- Lemma 13.27.3 (Stacks 06XS) (2): at the boundary degree, the canonical
homology comparison is bijective. -/

/- Lemma 13.27.3 (Stacks 06XS) (3): negative shifted morphisms between
single-degree objects vanish. -/

/- Lemma 13.27.3 (Stacks 06XS) (4): degree-zero shifted morphisms between
single-degree objects are ordinary morphisms in the abelian category. -/
@[stacks 06XS] #check
  @DerivedCategory.Single.ShiftedHom.zeroEquiv
