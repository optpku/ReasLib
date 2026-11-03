/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Tensor.PseudoCoherent.ModuleCat

/-!
# Lemma 15.103.3

@stack 0D2L
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.DerivedCategory

universe u

/- Lemma 15.103.3 (0D2L): the source equality
`R lim (K ⊗ᴸ Mₙ) = K ⊗ᴸ R lim Mₙ` is represented by the homotopy-limit property of the
canonical total right derived inverse limit.  The reusable statement is presentation-independent
and uses the fixed-left view of the canonical two-variable derived tensor bifunctor. -/

/- The exact product-comparison input acts on the degree-zero family inside `D(A)`, so it plugs
directly into the Milnor-triangle preservation API. -/

/- Presentation-independent companion for a caller that already has some homotopy-limit object. -/

/- The concrete bridge identifying stagewise evaluation with degree-zero stage embedding is
independently reusable for other derived functors of inverse systems. -/

