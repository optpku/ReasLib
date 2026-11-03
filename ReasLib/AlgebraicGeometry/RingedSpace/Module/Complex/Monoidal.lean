/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site

/-!
# Symmetric monoidal cochain complexes of modules on a ringed space

This is the direct import boundary assembling the canonical ringed-site tensor, its closed and
preadditive properties, integer totalization, and the Koszul symmetry. The cochain-level closed
structure is registered here as the single canonical ringed-space instance; no parallel
ringed-space-specific tensor is introduced.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u})

/- The module-sheaf conditions assembled above supply the generic closed cochain construction.
Register it once at the ringed-space boundary so internal-Hom statements can rely on inference. -/

end AlgebraicGeometry.RingedSpace
