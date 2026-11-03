/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.PBasis.Existence
public import ReasLib.FieldTheory.PBasis.Kaehler
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 15.46.2

The differential criteria and existence theorems for `p`-bases are owned directly by
`FieldExtension.PBasis`.

@stack 07P2
-/

/- Lemma 15.46.2, equivalence (1)--(2): differential criterion for `p`-independence. -/

/- Lemma 15.46.2, extension conclusion: every `p`-independent family extends to a `p`-basis. -/

/- Lemma 15.46.2, existence conclusion: every field extension in the source setting has a
`p`-basis. -/

/- Lemma 15.46.2, equivalence (a)--(b): differential basis criterion for a `p`-basis. -/

#check @FieldExtension.PBasis.differentials

end
