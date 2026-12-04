/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ChernClass
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.LocallyRinged
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

/-!
# Logarithmic forms and first Chern classes

This module brings together logarithmic forms, the de Rham Chern class
interface, and the cohomological description of Picard classes. The sheaf of
local generators of a line bundle is a torsor under the sheaf of units,
which supplies its first cohomology class. The imports also provide
pullback for line bundles and Picard classes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

variable {X S : Scheme.{u}}

namespace ChernComparison

end ChernComparison

end LogarithmicForms

end DeRham

end Scheme

end AlgebraicGeometry
