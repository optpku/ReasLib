/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.LinearAlgebra.Isomorphisms
public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import ReasLib.Order.Filtration
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtrations on Cohomology Modules

This file gives the explicit `ModuleCat` model of the filtration induced on the cohomology of a
two-step complex.  The categorical owner for arbitrary filtered complexes remains
`FilteredComplex.inducedCohomologyFiltration`; this leaf supplies the reusable kernel/range
quotient presentation and the linear equivalences needed by module-valued consumers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uR uPrev uMid uNext

noncomputable section

namespace ModuleCat

variable {R : Type uR} [Ring R]

namespace FilteredCohomology

variable {KPrev : Type uPrev} [AddCommGroup KPrev] [Module R KPrev]
variable {K : Type uMid} [AddCommGroup K] [Module R K]
variable {KNext : Type uNext} [AddCommGroup KNext] [Module R KNext]

namespace Stage

/-- The representative `(ker dNext ∩ F p) + range dPrev` of the induced filtration stage. -/
abbrev representative (dPrev : KPrev →ₗ[R] K) (dNext : K →ₗ[R] KNext)
    (F : ℤ → Submodule R K) (p : ℤ) : Submodule R K :=
  Order.Filtration.Subquotient.representative F dPrev.range dNext.ker p

/-- The quotient presentation of the `p`-th induced cohomology-filtration stage. -/
@[stacks 012R]
abbrev step (dPrev : KPrev →ₗ[R] K) (dNext : K →ₗ[R] KNext)
    (F : ℤ → Submodule R K) (p : ℤ) :=
  ↥(representative dPrev dNext F p) ⧸
    dPrev.range.submoduleOf (representative dPrev dNext F p)

/-- The quotient of filtered cycles by filtered boundaries. -/
abbrev cyclesQuotient (dPrev : KPrev →ₗ[R] K) (dNext : K →ₗ[R] KNext)
    (F : ℤ → Submodule R K) (p : ℤ) :=
  ↥(dNext.ker ⊓ F p) ⧸
    (dPrev.range ⊓ F p).submoduleOf (dNext.ker ⊓ F p)

end Stage

/-! ## Graded pieces -/

namespace GradedPiece

/-- The numerator in the textbook presentation of an induced cohomology graded piece. -/
abbrev representative (dNext : K →ₗ[R] KNext)
    (F : ℤ → Submodule R K) (p : ℤ) : Submodule R K :=
  dNext.ker ⊓ F p

/-- The denominator in the textbook presentation of an induced cohomology graded piece. -/
abbrev denominator (dPrev : KPrev →ₗ[R] K)
    (dNext : K →ₗ[R] KNext) (F : ℤ → Submodule R K) (p : ℤ) :
    Submodule R (representative dNext F p) :=
  (dNext.ker ⊓ F (p + 1)).submoduleOf (representative dNext F p) ⊔
    (dPrev.range ⊓ F p).submoduleOf (representative dNext F p)

namespace Presentation

/-- The explicit quotient presentation of the `p`-th induced cohomology graded piece. -/
abbrev quotient (dPrev : KPrev →ₗ[R] K)
    (dNext : K →ₗ[R] KNext) (F : ℤ → Submodule R K) (p : ℤ) :=
  ↥(representative dNext F p) ⧸ denominator dPrev dNext F p

end Presentation

end GradedPiece

namespace Stage

end Stage

namespace GradedPiece

namespace Presentation

end Presentation

end GradedPiece

end FilteredCohomology
end ModuleCat
