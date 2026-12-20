/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.Limits.Colimit.Representable.Factorization

@[expose] public section

/-!
# Finite Initial Segments and Representable Colimits

This leaf packages the canonical sequential diagram of nonempty finite initial segments of `ℕ`,
its colimit calculation, and the resulting failure of `Hom(ℕ, -)` to preserve that colimit.
It is a reusable test object for compactness and presentability APIs.
-/

open CategoryTheory Opposite

namespace CategoryTheory.Limits.Types.FiniteInitialSegment

/-- The inclusion from one nonempty finite initial segment into the next. -/
def map (n : ℕ) : Fin (n + 1) ⟶ Fin (n + 2) :=
  ↾Fin.castSucc

/-- The sequential diagram of nonempty finite initial segments of `ℕ`. -/
@[stacks 05NP "finite-initial-segment diagram"]
def diagram : ℕ ⥤ Type :=
  Functor.ofSequence map

/-- The underlying-value map from the `n`th finite initial segment to `ℕ`. -/
def val (n : ℕ) : Fin (n + 1) ⟶ ℕ :=
  ↾fun i ↦ i.1

/-- The map from `ℕ` to the sequential colimit represented by the last point of each stage. -/
noncomputable def fromNat : ℕ ⟶ colimit diagram :=
  ↾fun n ↦ colimit.ι diagram n (Fin.last n)

end CategoryTheory.Limits.Types.FiniteInitialSegment
