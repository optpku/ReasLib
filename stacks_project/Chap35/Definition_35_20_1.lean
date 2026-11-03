/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Germ
import StacksCheckRecall

@[expose] public section

/- Definition 35.20.1 (1): a germ of a scheme is a scheme together with a distinguished
point. -/
@[stacks 04QR] #check (AlgebraicGeometry.Scheme.Germ.of :
  (X : AlgebraicGeometry.Scheme) → X → AlgebraicGeometry.Scheme.Germ)

/- Definition 35.20.1 (2): morphisms of germs are neighborhood-defined pointed scheme
morphisms modulo agreement on a smaller open neighborhood. -/

/- Definition 35.20.1 (3): morphisms of germs compose by composing representatives on the
canonical smaller neighborhood. -/

