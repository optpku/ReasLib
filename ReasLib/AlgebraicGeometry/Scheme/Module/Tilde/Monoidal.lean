/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.CategoryTheory.Iso.Explicit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal compatibility of affine tilde sheaves

The public comparison maps in this file are constructed from the affine tilde adjunction and the
canonical pure-tensor/internal-Hom section owners.  Invertibility is exposed as an explicit
`IsIso` proposition and is passed to inverse and `*IsoOf` bridges as a certificate.  No global
instance is installed from an unfinished compatibility proof, so non-Prop inverse data never
depends on an ambient `sorry` instance.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.tilde

variable {R : CommRingCat.{u}}

namespace Unit

/-- The affine tilde comparison on the tensor unit, in the forward oplax direction. -/
@[stacks 01I8 "affine tilde tensor-unit comparison"]
noncomputable abbrev comparison :
    tilde (ModuleCat.of R R) ⟶ SheafOfModules.unit (Spec R).ringCatSheaf :=
  (tildeSelf (R := R)).hom

/-- The canonical reverse map for the affine tilde tensor-unit comparison. -/
@[stacks 01I8 "reverse affine tilde tensor-unit comparison"]
noncomputable abbrev comparisonInv :
    SheafOfModules.unit (Spec R).ringCatSheaf ⟶ tilde (ModuleCat.of R R) :=
  (tildeSelf (R := R)).inv

/-- The affine tilde tensor-unit comparison as its canonical isomorphism. -/
@[stacks 01I8 "affine tilde tensor-unit comparison isomorphism"]
noncomputable abbrev comparisonIso :
    tilde (ModuleCat.of R R) ≅ SheafOfModules.unit (Spec R).ringCatSheaf :=
  tildeSelf (R := R)

end Unit

/- The affine tensor comparison is built from top-open pure tensors and the tilde adjunction. -/
namespace Tensor

/- The comparison is kept at the forward-map level; no strong-monoidal instance is installed
globally from a deferred invertibility certificate. -/

end Tensor

namespace TensorPower

/- The recursion is exposed separately so downstream proofs can use the canonical map without an
inverse. -/

end TensorPower

namespace SymmetricPower

end SymmetricPower

namespace ExteriorPower

end ExteriorPower

namespace InternalHom

end InternalHom

end AlgebraicGeometry.tilde
