/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
Sources: https://github.com/abenenson/rellich-kondrachov
         https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The Borel measurable structure

In a section that uses the Borel σ-algebra on a topological space, mark `borel` and
`BorelSpace.of_borel` as local instances. This leaves the choice of measurable structure
outside that section unchanged.
-/

public section

attribute [local instance] borel in
/-- A topological space with its Borel σ-algebra is a Borel space. -/
theorem BorelSpace.of_borel (X : Type*) [TopologicalSpace X] :
    BorelSpace X := ⟨rfl⟩
