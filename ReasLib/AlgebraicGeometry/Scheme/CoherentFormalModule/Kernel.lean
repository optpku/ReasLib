/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Kernels of coherent formal modules

For a map of coherent formal modules, take its kernel on inverse-limit sheaves and quotient
by successive ideal powers. On an affine open this is the system `K / I ^ n K`, where `K` is
the kernel of the corresponding map of finite modules over the completed ring. This is also
the stable-quotient construction in Stacks tag 087X; the system of stagewise kernels generally
fails the formal-module quotient condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace Kernel

variable {F G : CoherentFormalModules X I} (f : F ⟶ G)

section LimitLift

variable {H : CoherentFormalModules X I} (g : H ⟶ F) (w : g ≫ f = 0)

end LimitLift

variable [IsNoetherian X]

variable {H : CoherentFormalModules X I} (g : H ⟶ F) (w : g ≫ f = 0)

end Kernel

end AlgebraicGeometry.Scheme.CoherentFormalModules
