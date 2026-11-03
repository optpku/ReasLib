/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Grp.Presheaf.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant.Chaotic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Underlying
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Evaluation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived lower shriek to a point

The derived projection-to-a-point functor for module sheaves forgets module structure to
additive presheaves and then applies the total derived colimit. On chaotic sites, extension of
scalars compares these functors, and constant coefficients give a factorization through the
derived category of modules over the coefficient ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
-- Local instance justification (defeq pin): moduleHasDerivedCategory reduces to moduleCat_hasDerivedCategory and hence HasDerivedCategory.standard; registering this existing presentation spelling pins the same standard localization for SheafOfModules without selecting another derived model.

open ComplexShape
open Opposite
open SheafOfModules.RingedSite
open RingedSite.Hom
open scoped CategoryTheory

noncomputable section

universe z u v w

namespace RingedSite.Hom.DerivedPoint

variable {C : Type u} [Category.{v} C]

section General

end General

namespace Chaotic

variable {O O' : Sheaf (⊥ : GrothendieckTopology C) RingCat.{w}}
variable [UnivLE.{max u v, w}]

namespace tensor

end tensor

namespace Comm

variable {R R' : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{w}}

end Comm

namespace Constant

variable {B : Type w} [Ring B]
variable {β : O ⟶ (constantSheaf (⊥ : GrothendieckTopology C) RingCat).obj (RingCat.of B)}

namespace functor

end functor

namespace Comm

variable {R : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{w}}
variable {B : Type w} [CommRing B]

namespace functor

end functor

end Comm

end Constant

end Chaotic

end RingedSite.Hom.DerivedPoint

end
