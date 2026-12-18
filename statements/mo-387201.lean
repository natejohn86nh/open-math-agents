import Mathlib

/-!
# MathOverflow 387201 — Are quasitrace extensions unique?

Source: https://mathoverflow.net/questions/387201
Credit: @natejohn86nh

Following Haagerup (*Quasitraces on Exact C*-Algebras Are Traces*, Definition 3.1) and
Blackadar–Handelman, a 1-quasitrace on a unital complex *-algebra (in particular a unital
C*-algebra `A` or its matrix algebra `M_n(A)`) is a function `τ : B → ℂ` satisfying
`τ(x* x) = τ(x x*) ≥ 0`, real-linearity on commuting self-adjoint elements, and
`τ(x + i y) = τ(x) + i τ(y)` for all self-adjoint `x, y`. A normalized 2-quasitrace on `A` is a
1-quasitrace with `τ(1) = 1` admitting a 1-quasitrace extension to `M_2(A)` along the `(0, 0)`
corner embedding. The question asks whether for every `n ≥ 2`, the extension of a normalized
2-quasitrace `τ` on a unital C*-algebra `A` to a 1-quasitrace on `M_n(A)` is unique.
-/

namespace OMA.S_mo_387201

/-- A 1-quasitrace on a unital complex `*`-algebra `B`: positive and tracial on `x* x`,
real-linear on commuting self-adjoint elements, and satisfying `τ(x + i y) = τ(x) + i τ(y)`
on self-adjoint elements. -/
def IsOneQuasitrace {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] (τ : B → ℂ) : Prop :=
  (∀ x : B, τ (star x * x) = τ (x * star x)) ∧
  (∀ x : B, (τ (star x * x)).im = 0 ∧ 0 ≤ (τ (star x * x)).re) ∧
  (∀ x y : B, IsSelfAdjoint x → IsSelfAdjoint y → Commute x y → τ (x + y) = τ x + τ y) ∧
  (∀ (r : ℝ) (x : B), IsSelfAdjoint x → τ ((r : ℂ) • x) = (r : ℂ) * τ x) ∧
  (∀ x y : B, IsSelfAdjoint x → IsSelfAdjoint y →
    τ (x + Complex.I • y) = τ x + Complex.I * τ y)

/-- A normalized 2-quasitrace on a unital complex `*`-algebra `A`: a 1-quasitrace with
`τ(1) = 1` that extends to a 1-quasitrace on `M_2(A)` along the `(0, 0)` corner embedding. -/
def IsNormalizedTwoQuasitrace {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (τ : A → ℂ) : Prop :=
  IsOneQuasitrace τ ∧
  τ 1 = 1 ∧
  ∃ τ₂ : Matrix (Fin 2) (Fin 2) A → ℂ,
    IsOneQuasitrace τ₂ ∧
    ∀ a : A, τ₂ (Matrix.single 0 0 a) = τ a

/-- For every unital C*-algebra `A`, every normalized 2-quasitrace `τ` on `A`, and every
`n ≥ 2`, any two 1-quasitrace extensions of `τ` to `M_n(A)` (agreeing with `τ` on the
`(0, 0)` corner) are equal. -/
theorem main :
    ∀ (A : Type) [NormedRing A] [StarRing A] [CStarRing A]
      [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A]
      (τ : A → ℂ),
      IsNormalizedTwoQuasitrace τ →
      ∀ (n : ℕ) (hn : 2 ≤ n) (τ₁ τ₂ : Matrix (Fin n) (Fin n) A → ℂ),
        IsOneQuasitrace τ₁ →
        IsOneQuasitrace τ₂ →
        (∀ a : A, τ₁ (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ a) = τ a) →
        (∀ a : A, τ₂ (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ a) = τ a) →
        τ₁ = τ₂ := by
  sorry

end OMA.S_mo_387201
