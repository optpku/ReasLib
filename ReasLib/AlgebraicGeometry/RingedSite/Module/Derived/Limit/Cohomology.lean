/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Limit.Basis
public import ReasLib.CategoryTheory.Sites.EnoughObjects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of basiswise-acyclic derived limits

This leaf owns the comparison between the cohomology sheaf of a sequential derived limit and the
ordinary inverse limit of the corresponding stage cohomology sheaves.  The local hypotheses are
the canonical `basiswiseAcyclic` and `basiswiseR1Vanishing` predicates, so the same bridge can be
used for any sequential tower of derived module objects.
-/

@[expose] public section

-- This is the standard quotient used by the named ringed-site models.
-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite.Hom.ModuleDerived.Limit
open scoped RingedSiteCohomology

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleDerived.Limit

variable [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleDerived.Limit

end
