/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.SectionsWithSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}
variable (Z : TopologicalSpace.Closeds X) (ℱ : X.Modules) (U : X.Opens)

/- The sheaf of sections supported in a closed subset is the kernel of restriction to its open
complement. -/
#check (AlgebraicGeometry.Scheme.Modules.sectionsWithSupportIn Z ℱ : X.Modules)

/- Its canonical map to the original module sheaf is the kernel inclusion. -/
#check (AlgebraicGeometry.Scheme.Modules.sectionsWithSupportInι Z ℱ :
  AlgebraicGeometry.Scheme.Modules.sectionsWithSupportIn Z ℱ ⟶ ℱ)

/- On each open, the range of the kernel inclusion is exactly the set of sections whose support
is contained in the closed subset. -/

/- Lemma 28.24.5 (1): if the open complement of `Z` is retrocompact, then every affine open
admits a finitely generated ideal cutting out its intersection with `Z`. -/

/- Lemma 28.24.5 (2): on an affine open cut out by a finitely generated ideal `I`, the supported
sections are exactly the sections annihilated by some power of `I`. -/

/- Lemma 28.24.5 (3): under the same retrocompactness hypothesis, the sheaf of supported sections
of a quasicoherent module sheaf is quasicoherent. -/

end AlgebraicGeometry.Scheme.Modules
