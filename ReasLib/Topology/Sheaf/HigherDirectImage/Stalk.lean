/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Topology.Sheaf.Cohomology.SpecializingPreimage
public import ReasLib.Topology.Sheaf.HigherDirectImage.Presheaf
public import ReasLib.Topology.Sheaves.Stalks.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of higher direct images

The stalk of a higher direct image is canonically the colimit of the cohomology presheaf over
open neighbourhoods. Composing this identification with the specializing-preimage comparison
gives the canonical map in Lemma 20.22.2.

Neither comparison map requires spectral hypotheses. Spectrality enters only in the theorem that
the final comparison is an isomorphism.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits
open TopCat.Sheaf.Cohomology

noncomputable section

universe u

namespace TopCat.Sheaf.HigherDirectImage.Stalk

variable {X Y : TopCat.{u}}

end TopCat.Sheaf.HigherDirectImage.Stalk

/- Audit the explicit comparison data. -/
