/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Simplicial.Module
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite.Localization
open SemiRepresentableFamily (OverSite   
   overMap)
open scoped SemiRepresentableFamily Simplicial

universe ι u v w z

section

variable  (X : S)

/- The slice ringed site carries the restricted structure sheaf O_X. -/

/- K determines the slice category; the named ambient ringed site also fixes
its topology and coefficients in each canonical construction. -/

/- Remark 85.16.6 (Ringed variant over an object): the total ringed site for a
simplicial semi-representable family over X. -/

section TotalMorphisms

variable [UnivLE.{max ι u v, w}]

/- The total augmentation lands in the ringed slice over X and is flat. -/

end TotalMorphisms

section TotalModules

/- The source topology is explicit because totalForget alone does not determine
it. Total lower shriek is left adjoint to inverse image. -/

end TotalModules

section DegreeMorphisms

variable (n : SimplexCategory)

section RingedMorphisms

variable [UnivLE.{max ι u v, w}]

/- Each degree augmentation lands in the same ringed slice and is flat. -/

end RingedMorphisms

section Modules

variable [UnivLE.{max ι v, z}]

/- Degree lower shriek is exact and left adjoint to restriction. -/

end Modules

end DegreeMorphisms

section Operators

variable {m n : SimplexCategory} (φ : m ⟶ n)

section RingedMorphisms

variable [UnivLE.{max ι u v, w}]

/- A simplex operator m ⟶ n induces a flat morphism from degree n to degree m. -/

end RingedMorphisms

section Modules

variable [UnivLE.{max ι v, z}]

/- Operator lower shriek has the same covariant direction, is exact, and is
left adjoint to module pullback. -/

end Modules

end Operators

section Fibers

variable (n : SimplexCategory)

section RingedMorphisms

variable [UnivLE.{max ι u v, w}]

/- Each fiber inclusion into the total ringed site is flat. -/

end RingedMorphisms

/- The fiber adjunction uses the canonical identification of restricted coefficients. -/

section Exactness

variable [UnivLE.{max ι u v, w}]

variable [UnivLE.{max ι v, z}]

/- Fiber lower shriek, with its canonical coefficient transport, is exact. -/

end Exactness

end Fibers

end
