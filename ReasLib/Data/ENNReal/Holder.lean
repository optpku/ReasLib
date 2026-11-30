module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.Real.ConjExponents

@[expose] public section

variable {p q : ENNReal}

namespace ENNReal.HolderConjugate

/-- A Hölder-conjugate pair canonically supplies the lower bound `1 ≤ p`. -/
theorem oneLeLeft (hpq : ENNReal.HolderConjugate p q) : 1 ≤ p :=
  @ENNReal.HolderConjugate.one_le p q hpq

/-- A Hölder-conjugate pair canonically supplies `Fact (1 ≤ p)`. -/
abbrev factOneLeLeft (hpq : ENNReal.HolderConjugate p q) : Fact (1 ≤ p) :=
  ⟨oneLeLeft hpq⟩

/-- A Hölder-conjugate pair canonically supplies the lower bound `1 ≤ q`. -/
theorem oneLeRight (hpq : ENNReal.HolderConjugate p q) : 1 ≤ q :=
  @ENNReal.HolderConjugate.one_le q p (@ENNReal.HolderConjugate.symm p q hpq)

/-- A Hölder-conjugate pair canonically supplies `Fact (1 ≤ q)`. -/
abbrev factOneLeRight (hpq : ENNReal.HolderConjugate p q) : Fact (1 ≤ q) :=
  ⟨oneLeRight hpq⟩

end ENNReal.HolderConjugate

namespace ENNReal

/-- The Hölder conjugate of an exponent at least one is also at least one. -/
instance factOneLeConjExponent (p : ENNReal) [Fact (1 ≤ p)] : Fact (1 ≤ conjExponent p) :=
  HolderConjugate.factOneLeRight (HolderConjugate.conjExponent Fact.out)

end ENNReal
