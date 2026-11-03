/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Exact.Site

@[expose] public section

/-!
# The Canonical Exact Structure on an Abelian Category

Short exact sequences form the canonical exact structure on an abelian category.  Its admissible
monomorphisms and epimorphisms are precisely the ordinary monomorphisms and epimorphisms.  The
associated singleton-epimorphism pretopology is exposed separately as the source-facing site.
-/

open CategoryTheory Limits

universe u v

namespace CategoryTheory

namespace ShortComplex.ShortExact

variable {A : Type u} [Category.{v} A] [Abelian A]

end ShortComplex.ShortExact

namespace ExactStructure

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace ofAbelian

end ofAbelian

end ExactStructure

namespace Abelian

variable (A : Type u) [Category.{v} A] [Abelian A]

end Abelian

end CategoryTheory
