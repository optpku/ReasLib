/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Torsion
import StacksCheckRecall

@[expose] public section

/-!
# Injectivity Detected by a Finite Principal-Open Family

@stack 0565

The Cech-family map, its scalar-multiplication comparison, and the intervening torsion criterion
are all owned by ReasLib.  This chapter item is therefore a direct semantic recall.
-/

/- Lemma 10.24.4 (0565): for a finite family, injectivity of the map to the family of away
localizations is equivalent to injectivity of coordinatewise multiplication by the denominators.
Finite products are the canonical Lean model of the source's finite direct sums. -/

#check @LocalizedModule.Away.Cech.smulFamilyMap

end
