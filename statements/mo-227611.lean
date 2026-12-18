import Mathlib

/-!
# MathOverflow 227611 — Do pseudo-differential operators preserve smoothness without compact support assumption?

Source: https://mathoverflow.net/questions/227611
Credit: @natejohn86nh

In Lawson–Michelsohn (*Spin Geometry*, Chapter III, Theorem 3.9), a pseudo-differential operator
`P : 𝒮(ℝⁿ; ℂᵏ) → 𝒮(ℝⁿ; ℂᵏ)` with matrix-valued symbol `p(x, ξ)` in the standard Hörmander class
`Sᵐ_{1,0}` is defined by
  `Pu(x) = (2π)^{-n/2} ∫ exp(-i ⟨x, ξ⟩) p(x, ξ) û(ξ) dξ`.
The question asks whether pseudolocality holds on arbitrary Sobolev spaces `L²_s(ℝⁿ; ℂᵏ)` without
assuming compact support of `u`: for every open `U ⊆ ℝⁿ`, if `u ∈ L²_s` is smooth on `U`, must
`Pu` also be smooth on `U`?
-/

namespace OMA.S_mo_227611

open MeasureTheory Filter Topology

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def euclidInner {n : ℕ} (x ξ : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j * ξ j

/-- The Hörmander symbol class `Sᵐ_{1,0}(ℝⁿ × ℝⁿ; M_k(ℂ))`: smooth matrix-valued symbols
`p(x, ξ)` whose iterated `x`- and `ξ`-derivatives satisfy the standard decay bounds
`‖D_x^a D_ξ^b p(x, ξ)‖ ≤ C (1 + ‖ξ‖)^(m - b)`. -/
def IsSymbol {n k : ℕ} (m : ℝ)
    (p : (Fin n → ℝ) → (Fin n → ℝ) → (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry p) ∧
  ∀ a b : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x ξ : Fin n → ℝ,
      ‖iteratedFDeriv ℝ a (fun x' => iteratedFDeriv ℝ b (fun ξ' => p x' ξ') ξ) x‖ ≤
        C * (1 + ‖ξ‖) ^ (m - (b : ℝ))

/-- Fourier transform on Schwartz functions `𝒮(ℝⁿ; ℂᵏ)` with Lawson–Michelsohn's sign convention:
`û(ξ) = (2π)^{-n/2} ∫ exp(i ⟨y, ξ⟩) u(y) dy`. -/
noncomputable def fourierHat {n k : ℕ}
    (u : SchwartzMap (Fin n → ℝ) (Fin k → ℂ)) (ξ : Fin n → ℝ) : Fin k → ℂ :=
  ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
    ∫ y : Fin n → ℝ, Complex.exp (Complex.I * (euclidInner y ξ : ℂ)) • u y

/-- Pseudo-differential operator `P` with matrix-valued symbol `p` acting on Schwartz functions:
`Pu(x) = (2π)^{-n/2} ∫ exp(-i ⟨x, ξ⟩) p(x, ξ) û(ξ) dξ`. -/
noncomputable def psido {n k : ℕ}
    (p : (Fin n → ℝ) → (Fin n → ℝ) → (Fin k → ℂ) →L[ℂ] (Fin k → ℂ))
    (u : SchwartzMap (Fin n → ℝ) (Fin k → ℂ)) (x : Fin n → ℝ) : Fin k → ℂ :=
  ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
    ∫ ξ : Fin n → ℝ,
      Complex.exp (-Complex.I * (euclidInner x ξ : ℂ)) • p x ξ (fourierHat u ξ)

/-- Squared Sobolev `L²_s`-norm of a Schwartz function `u ∈ 𝒮(ℝⁿ; ℂᵏ)`. -/
noncomputable def sobolevNormSq {n k : ℕ} (s : ℝ)
    (u : SchwartzMap (Fin n → ℝ) (Fin k → ℂ)) : ℝ :=
  ∫ ξ : Fin n → ℝ, (1 + ‖ξ‖ ^ 2) ^ s * ‖fourierHat u ξ‖ ^ 2

/-- A function `u : ℝⁿ → ℂᵏ` agrees a.e. on an open set `U` with a `C^∞` function on `U`. -/
def IsSmoothOnAE {n k : ℕ} (U : Set (Fin n → ℝ))
    (u : (Fin n → ℝ) → (Fin k → ℂ)) : Prop :=
  ∃ u' : (Fin n → ℝ) → (Fin k → ℂ),
    ContDiffOn ℝ (⊤ : ℕ∞) u' U ∧ ∀ᵐ x ∂(volume.restrict U), u x = u' x

/-- Pseudolocality without compact support: for any symbol `p ∈ Sᵐ_{1,0}`, any Sobolev index `s`,
any open `U ⊆ ℝⁿ`, and any `u ∈ L²_s(ℝⁿ; ℂᵏ)` represented by an `L²_s`-Cauchy sequence of
Schwartz functions `u_j → u` in `L²_loc` with `P u_j → v` in `L²_loc`, if `u` is smooth on `U`
then `v = Pu` is smooth on `U`. -/
theorem main :
    ∀ (n k : ℕ) (m s : ℝ)
      (p : (Fin n → ℝ) → (Fin n → ℝ) → (Fin k → ℂ) →L[ℂ] (Fin k → ℂ)),
      IsSymbol m p →
      ∀ (U : Set (Fin n → ℝ)), IsOpen U →
      ∀ (u v : (Fin n → ℝ) → (Fin k → ℂ))
        (seq : ℕ → SchwartzMap (Fin n → ℝ) (Fin k → ℂ)),
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
          sobolevNormSq s (seq i - seq j) < ε) →
        (∀ K : Set (Fin n → ℝ), IsCompact K →
          Tendsto (fun j => ∫ x in K, ‖seq j x - u x‖ ^ 2) atTop (𝓝 0)) →
        (∀ K : Set (Fin n → ℝ), IsCompact K →
          Tendsto (fun j => ∫ x in K, ‖psido p (seq j) x - v x‖ ^ 2) atTop (𝓝 0)) →
        IsSmoothOnAE U u →
        IsSmoothOnAE U v := by
  sorry

end OMA.S_mo_227611
