/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.ParasiticCohomology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.SmallSections
import StacksCheckRecall

/-!
# Vanishing and pushforward of parasitic modules on algebraic stacks

Parasitic modules have vanishing cohomology and parasitic higher direct images
in the étale and fppf topologies.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

section Cohomology

variable {X : GroupoidsOver S} 
variable {τ : StandardTopology} (hτ : τ = .etale ∨ τ = .fppf)

variable (i : ℕ) 

/- Lemma 103.9.3 (1): a parasitic module on an algebraic stack has vanishing
cohomology in every degree for the étale or fppf topology. -/

end Cohomology

section HigherDirectImage

variable {X Y : GroupoidsOver S}  
variable {τ : StandardTopology} (hτ : τ = .etale ∨ τ = .fppf) 

variable (i : ℕ)

/- Lemma 103.9.3 (2): every higher direct image of a parasitic module along a
morphism of algebraic stacks is parasitic in the étale or fppf topology. -/

end HigherDirectImage

end AlgebraicGeometry.GroupoidsOver
