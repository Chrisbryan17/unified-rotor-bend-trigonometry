import Rotor.Core

namespace URBT
namespace Optional

/-- Optional quotient-style presentation placeholder.
The concrete `KNum κ` model is already sufficient for the main library;
this file simply records the intended future bridge to the quotient presentation
`ℝ[ε]/(ε^2 + κ)` without axiomatically postulating any equivalence. -/
structure QuotientModelNote where
  κ : ℝ
  comment : String

/-- A concrete marker noting that the quotient presentation is still optional. -/
def quotientModelNote (κ : ℝ) : QuotientModelNote :=
  ⟨κ, "Bridge to the quotient presentation can be added later without changing the main concrete theory."⟩

@[simp] theorem quotientModelNote_κ (κ : ℝ) : (quotientModelNote κ).κ = κ := rfl

end Optional
end URBT
