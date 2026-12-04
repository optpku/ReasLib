/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.IdealQuotient.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.ClosedImmersion.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.RankLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Normal sheaves and exterior powers for closed immersions

This module collects the normal sheaf, exterior powers of module sheaves, rank loci
for finite locally free sheaves, and regularity conditions for immersions.
It also exposes the derived internal-Hom interfaces for ideal quotients and for
pushforward along closed immersions, together with derived restriction to open subspaces.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open DerivedCategory RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.IsKoszulRegularClosedImmersion

end AlgebraicGeometry.IsKoszulRegularClosedImmersion

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

namespace IsNormalExteriorShift

end IsNormalExteriorShift

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
