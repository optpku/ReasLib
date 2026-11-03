/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.Chain
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (S : ShortComplex (ChainComplex C ℤ))
variable (σ : ∀ n : ℤ, (S.degreewise n).Splitting) (n : ℤ)

/- Lemma 12.14.4: a degreewise splitting of a short complex of chain complexes determines the
canonical connecting map `S.X₃ ⟶ S.X₁⟦-1⟧`. -/

/- The raw component is available independently of the chain-map compatibility proof. -/
#check (ChainComplex.homOfDegreewiseSplit.coordinate S σ n :
  S.X₃.X n ⟶ S.X₁.X (n - 1))

/- Its component is the textbook composite of the section, differential, and retraction. -/

