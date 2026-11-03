/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FinitePresentation.Noetherian
public import ReasLib.Algebra.Module.Injective.ResidueField
public import ReasLib.Algebra.Module.MatlisDuality.ArtinianCopresentation
import StacksCheckRecall

@[expose] public section

universe u v w

/- Lemma 47.7.7 (1): over a Noetherian local ring, the ascending chain condition,
finite generation, and the existence of a finite free presentation are equivalent. -/

/- Lemma 47.7.7 (2): over a Noetherian local ring, the descending chain condition
is equivalent both to maximal-ideal-power torsion with finite socle and to admitting
a finite copresentation by a chosen injective hull of the residue field. -/

