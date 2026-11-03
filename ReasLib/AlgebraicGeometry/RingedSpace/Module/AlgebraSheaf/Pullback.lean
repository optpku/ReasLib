/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Exterior
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparisons for algebra sheaves

The tensor, exterior, and symmetric algebra sheaves are sheafifications of their sectionwise
counterparts.  For a morphism of ringed spaces, scalar change along the structure-sheaf map gives
an explicit map between the sectionwise algebras.  Transposing its sheafification across the
pullback-pushforward adjunction produces the canonical pullback comparison.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory CategoryTheory.MonoidalCategory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.TensorAlg.Pullback

variable {X Y : RingedSpace.{u}}

/- The comparison isomorphism currently has one unavoidable categorical data gate: the
  invertibility statement above.  The selected inverse is named below so downstream code does
  not repeatedly select `CategoryTheory.inv`. -/

end AlgebraicGeometry.RingedSpace.TensorAlg.Pullback

namespace AlgebraicGeometry.RingedSpace.ExteriorAlg.Pullback

variable {X Y : RingedSpace.{u}}

/- The comparison isomorphism has one unavoidable categorical invertibility gate above.  The
  selected inverse is named below as the reusable data owner. -/

end AlgebraicGeometry.RingedSpace.ExteriorAlg.Pullback

namespace AlgebraicGeometry.RingedSpace.SymmetricAlg.Pullback

variable {X Y : RingedSpace.{u}}

/- The comparison isomorphism has one unavoidable categorical invertibility gate above.  The
  selected inverse is named below as the reusable data owner. -/

end AlgebraicGeometry.RingedSpace.SymmetricAlg.Pullback
