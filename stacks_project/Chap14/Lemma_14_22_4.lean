/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.Sum
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.SourceSum
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.ShortComplex
import StacksCheckRecall

@[expose] public section

/-!
@stack 0192

# Source-facing bridge for Lemma 14.22.4

The reusable chain-level model is `ChainComplex.disk`; its Dold-Kan image and the resulting short
exact sequence are owned by the Eilenberg-MacLane extension module.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
variable (A : 𝒜) (k : ℕ)

/- Lemma 14.22.4 (1): the extension from `K(A, k)` to `K(A, k + 1)` is short exact. -/

/- Lemma 14.22.4 (2): the extension is split after evaluation in every simplicial degree. -/

variable (n : ℕ)

/- The source's final-face convention presents the degree-`n` term as the coproduct indexed by the
two adjacent families of simplex epimorphisms. -/

variable {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (a : extension.Index k n)

/- In the source's final-face convention, the simplicial structure map sends a summand along the
partial pullback of its indexing epimorphism, and sends it to zero when that pullback is absent. -/

#check extension.Index.last.hom

/- The canonical d₀-oriented presentation is the same object with the index transported by order
reversal. -/

#check (ChainComplex.disk A k : ChainComplex 𝒜 ℕ)
#check (ChainComplex.twoTerm (𝟙 A) k : ChainComplex 𝒜 ℕ)
#check (ChainComplex.disk.upperIso A k)
#check (ChainComplex.disk.lowerIso A k)

#check extension.Index

end CategoryTheory.SimplicialObject.eilenbergMacLane
