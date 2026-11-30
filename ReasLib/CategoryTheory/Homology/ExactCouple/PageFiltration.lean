/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.ExactCouple.Derived
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageFiltration

/-!
# Page Filtrations from Exact Couples

The classical kernel-image filtration is compared with a spectral sequence assembled from an
explicit `Derived.Construction`. Concrete quotient maps accept the comparison evidence they use;
the comparison theorems themselves remain proposition-valued.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace ExactCouple

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The canonical monoid power of an exact-couple outer endomorphism. -/
@[stacks 011T]
abbrev alphaPow (X : ExactCouple C) (r : ℕ) : End X.A :=
  (End.of X.α) ^ r

namespace AlphaPow

end AlphaPow

/-- The closed-form cycle piece `f⁻¹(Im(α^r))` inside the initial page object. -/
@[stacks 011T]
abbrev cyclesSubobject (X : ExactCouple C) (r : ℕ) : Subobject X.E :=
  (Subobject.pullback X.f).obj (imageSubobject (X.alphaPow r).asHom)

/-- The closed-form boundary piece `g(Ker(α^r))` inside the initial page object. -/
@[stacks 011T]
abbrev boundariesSubobject (X : ExactCouple C) (r : ℕ) : Subobject X.E :=
  imageSubobject ((kernelSubobject (X.alphaPow r).asHom).arrow ≫ X.g)

namespace Derived.Page

/-- The quotient class represented by `y ≫ g`, using an explicit class map and factorization. -/
@[stacks 011T]
noncomputable def boundaryClassMap
    (K : Derived.Construction C) (X : ExactCouple C) {T : C} (r : ℕ)
    (q : (X.cyclesSubobject r : C) ⟶ (K.iterate X r).E)
    (y : T ⟶ X.A) (hfactor : (X.cyclesSubobject r).Factors (y ≫ X.g)) :
    T ⟶ (K.iterate X r).E :=
  (X.cyclesSubobject r).factorThru (y ≫ X.g) hfactor ≫ q

/- The representative formula is stated directly on the iterated page object, avoiding a
definitionally identical quotient wrapper. -/

end Derived.Page

end ExactCouple
end CategoryTheory
