/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution

/-! Higher direct images across a closed immersion. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace

noncomputable section
universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `cohomologyOver`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {Z X Y : AlgebraicSpace S}
variable (i : Z ⟶ X) [IsClosedImmersion i] (f : X ⟶ Y)

/-- Injective resolutions supply monomorphisms into their degree-zero injectives. -/
private theorem enoughInjectivesOfResolutions (A : Type*) [Category A] [Abelian A]
    [HasInjectiveResolutions A] : EnoughInjectives A where
  presentation M := ⟨{
    J := (injectiveResolution M).cocomplex.X 0
    f := (injectiveResolution M).ι.f 0
    mono := Limits.mono_of_isLimit_fork (injectiveResolution M).isLimitKernelFork }⟩

section DerivedModels

end DerivedModels

end AlgebraicGeometry.AlgebraicSpace.Modules
