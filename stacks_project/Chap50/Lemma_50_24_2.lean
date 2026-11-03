/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap50.Situation_50_24_1
import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.StructureSheaf.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.StructureSheafPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

/- Lemma 50.24.2 (1): in Situation 50.24.1, the pushforward algebra
`f_*𝒪_X` is finite étale over `S`, expressed by an explicit relative-spectrum model. -/

/- Lemma 50.24.2 (2): in Situation 50.24.1, locally on `S` the derived
pushforward `Rf_*𝒪_X` is the direct sum of `f_*𝒪_X` in degree zero and a perfect
object of Tor amplitude in `[1, ∞)`. -/

/- Lemma 50.24.2 (3): in Situation 50.24.1, the map
`f_*𝒪_X ⟶ f_*Ω¹_{X/S}` induced by the relative differential is zero. -/

