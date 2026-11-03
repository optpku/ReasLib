/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Criteria
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Stability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Openness
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FiniteSeparableCoproduct
public import ReasLib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.RingTheory.RingHom.Etale.StandardSmooth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

universe u

/- Proposition 59.26.2 (1): a scheme over a field is étale exactly when it is a disjoint union
of spectra of finite separable field extensions. -/

/- Proposition 59.26.2 (2): étaleness is equivalent to local finite presentation, flatness, and
finite-separable étale fibres. -/

/- Proposition 59.26.2 (3): étaleness is also equivalent to flatness,
unramifiedness, and local finite presentation. -/

/- Proposition 59.26.2 (4): the ring-map Jacobian criterion for étaleness. -/

/- Proposition 59.26.2 (5): étale morphisms are stable under base change. -/

/- Proposition 59.26.2 (6): compositions of étale morphisms are étale. -/

/- Proposition 59.26.2 (7): pullbacks of étale morphisms remain étale. -/

/- Proposition 59.26.2 (8): products of étale morphisms are étale. -/

/- Proposition 59.26.2 (9): an étale morphism has relative dimension zero. -/

/- Proposition 59.26.2 (10): an étale morphism preserves reducedness. -/

/- Proposition 59.26.2 (11): an étale morphism preserves regularity. -/

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]

/- Proposition 59.26.2 (12): étale morphisms are open. -/

end

/- Proposition 59.26.2 (13): an S-morphism between schemes étale over S is étale. -/

