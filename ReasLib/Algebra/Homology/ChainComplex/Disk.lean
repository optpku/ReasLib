/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.TwoTerm
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Disk chain complexes

The disk complex on `A` in degree `k` is the specialization of `ChainComplex.twoTerm` to
`𝟙 A`. This file exposes the representation-independent endpoint, differential, functorial,
splitting, and exactness API of that specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The disk complex on `A`, with identity differential from degree `k + 1` to degree `k`. -/
@[stacks 0192 "disk chain complex"]
noncomputable abbrev disk (A : C) (k : ℕ) : ChainComplex C ℕ :=
  twoTerm (𝟙 A) k

namespace disk

/-- The canonical identification of the upper term of a disk complex with its coefficient
object. -/
@[stacks 0192 "upper term of a disk chain complex"]
noncomputable abbrev upperIso (A : C) (k : ℕ) :
    (disk A k).X (k + 1) ≅ A :=
  twoTerm.upperIso (𝟙 A) k

/-- The canonical identification of the lower term of a disk complex with its coefficient
object. -/
@[stacks 0192 "lower term of a disk chain complex"]
noncomputable abbrev lowerIso (A : C) (k : ℕ) :
    (disk A k).X k ≅ A :=
  twoTerm.lowerIso (𝟙 A) k

namespace map

end map

/-- The canonical inclusion of the lower single complex into a disk complex. -/
@[stacks 0192 "lower single-complex inclusion into a disk complex"]
noncomputable abbrev ιApp (A : C) (k : ℕ) :
    (single C (ComplexShape.down ℕ) k).obj A ⟶ disk A k :=
  twoTerm.ιApp (Arrow.mk (𝟙 A)) k

namespace ι

end ι

/-- The canonical projection from a disk complex onto the upper single complex. -/
@[stacks 0192 "upper single-complex projection from a disk complex"]
noncomputable abbrev πApp (A : C) (k : ℕ) :
    disk A k ⟶ (single C (ComplexShape.down ℕ) (k + 1)).obj A :=
  twoTerm.πApp (Arrow.mk (𝟙 A)) k

namespace π

end π

namespace shortComplex

end shortComplex

end disk

section Splitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

namespace disk.degree

/-- The degreewise retraction from a disk complex onto its lower single summand. -/
@[stacks 0192 "degreewise retraction of a disk complex"]
noncomputable abbrev retraction (A : C) (k n : ℕ) :
    (disk A k).X n ⟶ ((single C (ComplexShape.down ℕ) k).obj A).X n :=
  twoTerm.degree.retraction (Arrow.mk (𝟙 A)) k n

/-- The degreewise section of the upper single quotient into a disk complex. -/
@[stacks 0192 "degreewise section of a disk complex"]
noncomputable abbrev section_ (A : C) (k n : ℕ) :
    ((single C (ComplexShape.down ℕ) (k + 1)).obj A).X n ⟶ (disk A k).X n :=
  twoTerm.degree.section_ (Arrow.mk (𝟙 A)) k n

namespace laws

end laws

end disk.degree

end Splitting

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

end Abelian

end ChainComplex
