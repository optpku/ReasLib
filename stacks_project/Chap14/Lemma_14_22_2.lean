/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension.Comparison
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.Hom
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
import Mathlib.CategoryTheory.Abelian.Basic
import StacksCheckRecall

@[expose] public section

/-!
@stack 0190

# Source-facing facade for Lemma 14.22.2

The reusable Hom descriptions, degreewise Kan-extension decompositions, structure maps, and
comparison coefficients are owned by
`ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Single.KanExtension`.
-/

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory Simplicial
open scoped SimplexCategory.Truncated Simplicial

noncomputable section

universe v u

namespace CategoryTheory

/- The ambient comparison is owned independently of the concentrated-object computation. -/
#check SimplicialObject.Truncated.adjointTriple

namespace SimplicialObject.Truncated.concentrated

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (B : A) (k n : ℕ) (V : SimplicialObject.Truncated A k)

/- Lemma 14.22.2 (1): maps from the concentrated object are top-degree maps satisfying
the face-vanishing condition. -/

/- Lemma 14.22.2 (1): maps to the concentrated object are top-degree maps satisfying
the degeneracy-vanishing condition. -/

/- Lemma 14.22.2 (2): the degree-`n` skeleton is the biproduct indexed by epimorphisms
`[n] ⟶ [k]`. -/

/- The reusable decomposition is natural in the coefficient object. -/

variable {n' : ℕ} (f : ⦋n⦌ ⟶ ⦋n'⦌) (a : EpiHom ⦋n'⦌ ⦋k⦌)

/- The reusable structure-map formula treats the epic and nonepic cases uniformly through
partial precomposition of the summand index. -/

variable (h_epi : Epi (f ≫ a.hom)) (h_not_epi : ¬ Epi (f ≫ a.hom))

/- Lemma 14.22.2 (3): a skeleton structure map carries an epic summand to the summand
indexed by the composite. -/

/- Lemma 14.22.2 (3): a skeleton structure map is zero on a summand whose composite is
not epic. -/

/- Lemma 14.22.2 (4): the degree-`n` coskeleton is the biproduct indexed by
monomorphisms `[k] ⟶ [n]`. -/

/- The reusable decomposition is natural in the coefficient object. -/

variable (b : MonoHom ⦋k⦌ ⦋n⦌)

/- The reusable dual formula treats the monic and nonmonic cases uniformly through partial
postcomposition of the factor index. -/

variable (h_mono : Mono (b.hom ≫ f)) (h_not_mono : ¬ Mono (b.hom ≫ f))

/- Lemma 14.22.2 (5): a coskeleton structure map carries a monic projection to the
projection indexed by the composite. -/

/- Lemma 14.22.2 (5): a coskeleton structure map followed by a projection is zero when
the composite is not monic. -/

variable (a' : EpiHom ⦋n⦌ ⦋k⦌) (b' : MonoHom ⦋k⦌ ⦋n⦌)

/- Lemma 14.22.2 (6): a comparison coefficient is the identity exactly when the
monomorphism is a section of the epimorphism, and is zero otherwise. -/

/- The reusable comparison matrix and its coefficient formula are natural in `B`. -/

/- Each matrix entry is already an equality of natural transformations. -/

/- The reusable comparison API also exposes monicity one simplicial degree at a time. -/

/- Lemma 14.22.2 (7): the canonical comparison from the skeleton to the coskeleton of
the concentrated truncated object is a monomorphism. -/

end SimplicialObject.Truncated.concentrated

end CategoryTheory
