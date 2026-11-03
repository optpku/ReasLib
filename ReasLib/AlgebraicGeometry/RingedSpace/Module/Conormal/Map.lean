/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition

/-!
# Conormal sheaves and comparison maps on ringed spaces

The conormal sheaf of a morphism of ringed spaces is the kernel-cotangent sheaf of its
inverse-image structure-sheaf map. A commutative square induces a canonical pullback comparison,
whose sectionwise construction applies the ambient coefficient map to kernel representatives.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {Z X Z' X' : RingedSpace.{u}}

namespace Conormal

variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}

end Conormal

end AlgebraicGeometry.RingedSpace.Hom
