/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.TopDimension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.RHom

/-!
# Dualizing complexes and local-cohomological dimension

This module re-exports normalized dualizing complexes over Noetherian local rings.
Normalization requires the derived Hom from the residue field to recover the
residue field in degree zero. The public imports also expose module `RHom`,
its comparison with derived internal Hom in a closed monoidal structure, and
the ingredients for studying local cohomology in top dimension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

noncomputable section

universe u

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
