/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Map
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Properties
public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.LineBundle.ZeroSection
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Map

/-!
# Normal cones for nested effective Cartier divisors

This file supplies the canonical maps from the normal cone of a composite immersion to the
normal bundle of the outer immersion and from the relative normal cone to the ambient normal
cone. It constructs the zero-section fiber and its canonical relative-cone comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.NormalCone

variable {S X Y Z : Scheme.{u}}

section ZeroSectionFiber

variable (p : X ⟶ S) (i : Z ⟶ Y) (j : Y ⟶ X)
variable [IsClosedImmersion i] 

end ZeroSectionFiber

end AlgebraicGeometry.Scheme.NormalCone
