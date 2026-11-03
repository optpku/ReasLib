/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.ComparisonData
import StacksCheckRecall

/-!
# Lemma 25.5.3 compatibility

The natural comparison and bifunctorial spectral-sequence system are owned by
`ReasLib.CategoryTheory.Sites.Hypercovering.Cech.ComparisonData`. This file preserves the
chapter import path and source label.
-/

/- Lemma 25.5.3 (1): the Cech complex of a fixed-target hypercovering maps naturally in the
coefficient sheaf to derived cohomology over the target object in `D⁺`. -/

/- Lemma 25.5.3 (1), degreewise consequence. -/

/- The degreewise comparison admits the stronger refinement-natural packaging used by the
colimit API. -/

/- Lemma 25.5.3 (2): the first-quadrant spectral sequence is functorial in the hypercovering and
coefficient sheaf, has `E₂^{p,q}` equal to Čech cohomology of the canonical cohomology presheaf,
and abuts to objectwise sheaf cohomology. -/

