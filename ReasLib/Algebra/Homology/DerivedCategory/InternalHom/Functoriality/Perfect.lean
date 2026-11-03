/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.Tactic.CrossRefAttribute

/-!
# Perfectness criteria for derived internal-Hom comparisons

@stack 0ATK
@stack 0A68

This leaf collects the finiteness criteria used by the tensor-left and tensor-right comparison
maps.  It is a standard-universe module facade because the project `IsPerfect` and
`IsPseudoCoherent` predicates are owned at the canonical `ModuleCat` derived category.  The
comparison maps themselves still consume an explicit closed owner and fixed-right tensor model;
no selected structure is installed here.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped _root_.DerivedInternalHom

namespace CategoryTheory.DerivedCategory.InternalHom

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

namespace TensorLeft

end TensorLeft

namespace TensorRight

end TensorRight

end CategoryTheory.DerivedCategory.InternalHom
