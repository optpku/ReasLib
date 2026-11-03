/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.StrictHenselization.Comparison
public import ReasLib.RingTheory.Henselian.StrictHenselization.BaseChange.AtPrime.QuasiFinite
import StacksCheckRecall

@[expose] public section

/-!
# Quasi-finite base change of strict henselizations

@stack 05WR

Lemma 10.156.3 is recalled through the explicit-comparison API.  A compatible
residue-field map determines a propositionally unique local comparison, while
the source comparison is covered by a reusable theorem for every supplied
local comparison under the quasi-finite hypotheses.  No canonical map is
selected as public data.
-/

/- Lemma 10.156.3, tag `05WR`: a compatible map of residue fields lifts to a
propositionally unique local comparison between strict henselizations of
`Localization.AtPrime p` and `Localization.AtPrime q`; when `R → S` is
finite type and quasi-finite at `q`, the target is identified with a tensor
localization.  The source comparison is finite with finite purely
inseparable residue-field extension, and the library API generalizes these
conclusions to every such explicit local comparison. -/

