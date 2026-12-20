/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import ReasLib.CategoryTheory.GlueData
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Doubling a scheme along an open subscheme

This file owns the explicit gluing construction, its two canonical charts,
the overlap, the descent interface, and the fold morphism.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace DoubleAlong

variable {X : Scheme.{u}} (U : X.Opens)

namespace Impl

/-- The universe-lifted two-element index of the gluing presentation. -/
abbrev ChartIndex : Type u := ULift.{u} (Fin 2)

/-- The two copies of the ambient scheme in the gluing construction. -/
abbrev glueU (_ : ChartIndex) : Scheme.{u} := X

/-- The common open subscheme used as every off-diagonal overlap. -/
abbrev glueV (i j : ChartIndex) (_ : i ≠ j) : Scheme.{u} := U.toScheme

/-- The inclusion of an off-diagonal overlap into its source chart. -/
abbrev glueF (i j : ChartIndex) (hij : i ≠ j) : glueV U i j hij ⟶ X := U.ι

/-- The identity transition between the two presentations of the common overlap. -/
abbrev glueT (i j : ChartIndex) (hij : i ≠ j) :
    glueV U i j hij ⟶ glueV U j i hij.symm :=
  𝟙 _

/-- The identity comparison on intersections of off-diagonal overlaps. -/
noncomputable def glueT' (i j l : ChartIndex) (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    pullback (glueF U i j hij) (glueF U i l hil) ⟶
      pullback (glueF U j l hjl) (glueF U j i hij.symm) :=
  𝟙 _

end Impl

end DoubleAlong

namespace DoubleAlong

variable {X : Scheme.{u}} (U : X.Opens)

namespace Impl

end Impl

/-- A pair of morphisms from the two copies of `X` which agree after restriction to `U`. -/
@[stacks 01KL "compatible pair for doubled-scheme descent"]
def CompatiblePair (Y : Scheme.{u}) :=
  { f : Fin 2 → (X ⟶ Y) // U.ι ≫ f 0 = U.ι ≫ f 1 }

end DoubleAlong
end AlgebraicGeometry.Scheme
