/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import ReasLib.RepresentationTheory.Weil.MixedModel.ZeroTermLaw

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

/-! Part of: Schrödinger and mixed models of the Weil representation; action of parabolic subgroups
(known result; see ReasLib.RepresentationTheory.Weil.MixedModel.ZeroTermLaw).

This file: Standard polarisation of the hyperbolic space as a splitting. -/

/-- The splitting of hyperbolic space of rank 2p over the zero space, with l the first p and k
the last p basis vectors. -/
noncomputable def hyperbolicSplitting E p [Field E] [CMType E] [WeilData E] [Fintype p] :
  (hypSpace E p).Splitting (stdSpace E Empty)
  p := by use .fromRows 0 1, .fromRows 1 0, 0 <;> first | (ext ⟨⟩; done) | simp +arith
