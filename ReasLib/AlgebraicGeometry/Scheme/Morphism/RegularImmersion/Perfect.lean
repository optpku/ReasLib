/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Implications
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.Noetherian
public import ReasLib.RingTheory.Ideal.Regularity.ProjectiveDimension
public import ReasLib.RingTheory.Ideal.Regularity.TorDimension
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Perfectness and regular immersions

Regular and Koszul-regular immersions are perfect. Conversely, a perfect
immersion into a locally Noetherian scheme is regular when its conormal sheaf
is finite locally free.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsKoszulRegularImmersion

end AlgebraicGeometry.IsKoszulRegularImmersion

namespace AlgebraicGeometry.IsRegularImmersion

end AlgebraicGeometry.IsRegularImmersion

namespace AlgebraicGeometry.IsImmersion

end AlgebraicGeometry.IsImmersion

namespace AlgebraicGeometry

end AlgebraicGeometry
