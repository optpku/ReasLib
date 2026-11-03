/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RankLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.RankChowProduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.RankGluedChern

/-!
# Chern classes of finite locally free modules of non-constant rank

In Situation 82.2.1, a finite locally free module on a good algebraic space
decomposes into clopen rank loci. Chern classes are the identity bivariant
classes that preserve the resulting Chow-group product and act by the
constant-rank operations on each factor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.ChernClass
open TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ChernClass

section

variable {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
     [IsQuasiSeparated B]
    (δ : Points B → ℤ) 
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
     
    (g : Y ⟶ X) [QuasiSeparated (g ≫ f)] [LocallyOfFiniteType (g ≫ f)]
    (i r : ℕ) (k : ℤ) 

/- The clopen rank loci cover the space and are pairwise disjoint. -/

/- Pullback induces the corresponding rank decomposition on every test space. -/

/- In every integer degree, the Chow group is the full product of the rank factors. -/

/- Remark 82.28.5: A finite locally free module on a good algebraic space
splits along its clopen rank loci. Pullback preserves this decomposition,
and the Chow groups of each good test space are products of the rank factors.
Its Chern classes are bivariant classes for the identity morphism: they
preserve these products and act by the constant-rank Chern operations on each
factor. Such a module can have nonzero Chern classes in infinitely many degrees. -/

end

/- A single finite locally free module need not have an eventual vanishing bound. -/

end AlgebraicGeometry.AlgebraicSpace.ChernClass
