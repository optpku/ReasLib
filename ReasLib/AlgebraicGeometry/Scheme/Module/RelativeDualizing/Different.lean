/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Annihilator
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport.Annihilator

/-!
# Relative dualizing sheaves and the different

This module collects the affine-section constructions for relative dualizing sheaves
and the theory of annihilators of coherent modules. The scheme-theoretic support
interface describes the associated closed subscheme by the annihilator ideals of
the modules of sections on affine opens.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

variable {X Y : Scheme.{u}} {f : Y ⟶ X}
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [LocallyOfFiniteType f] [LocallyQuasiFinite f]

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
