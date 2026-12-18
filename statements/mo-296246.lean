import Mathlib

/-!
# MathOverflow 296246 — Does Thompson's group $V$ have property AP?

Source: https://mathoverflow.net/questions/296246
Credit: @natejohn86nh

A discrete group $\Gamma$ has the Haagerup–Kraus Approximation Property (property AP) if there
exists a net $(\phi_i)_{i \in I}$ of finitely supported functions on $\Gamma$ converging weak$^*$
to $1$ in the space $B_2(\Gamma) = M_0 A(\Gamma)$ of completely bounded Fourier (Herz–Schur)
multipliers, i.e., $w(\phi_i) \to w(1)$ for every $w \in Q(\Gamma)$ in the canonical predual of
$B_2(\Gamma)$. The question asks whether Thompson's group $V$ has property AP.
-/

namespace OMA.S_mo_296246

open scoped InnerProductSpace
open Filter Topology

/-- Cylinder set of infinite binary sequences starting with a finite prefix `w`. -/
def cylinder (w : List Bool) : Set (ℕ → Bool) :=
  { s | ∀ k : Fin w.length, s k.val = w.get k }

/-- Prepend a finite binary prefix `w` to an infinite binary sequence `s`. -/
def appendPrefix (w : List Bool) (s : ℕ → Bool) : ℕ → Bool :=
  fun n => if h : n < w.length then w.get ⟨n, h⟩ else s (n - w.length)

/-- A family of finite binary prefixes forms a clopen partition of Cantor space `ℕ → Bool`. -/
def IsPrefixPartition {m : ℕ} (u : Fin m → List Bool) : Prop :=
  (∀ i j : Fin m, i ≠ j → Disjoint (cylinder (u i)) (cylinder (u j))) ∧
  (⋃ i : Fin m, cylinder (u i)) = Set.univ

/-- A permutation of Cantor space `ℕ → Bool` belongs to Thompson's group `V` if it acts by
replacing prefixes between two finite cylinder partitions. -/
def IsThompsonV (g : Equiv.Perm (ℕ → Bool)) : Prop :=
  ∃ (m : ℕ) (u v : Fin m → List Bool),
    IsPrefixPartition u ∧
    IsPrefixPartition v ∧
    ∀ (i : Fin m) (s : ℕ → Bool), g (appendPrefix (u i) s) = appendPrefix (v i) s

/-- Thompson's group `V` as a subgroup of `Equiv.Perm (ℕ → Bool)`.
Since `IsThompsonV` is closed under identity, composition, and inverse, its subgroup closure
has the same carrier. -/
def ThompsonV : Subgroup (Equiv.Perm (ℕ → Bool)) :=
  Subgroup.closure { g : Equiv.Perm (ℕ → Bool) | IsThompsonV g }

/-- A function `φ : Γ → ℂ` has Herz–Schur (completely bounded Fourier multiplier) norm at most `C`
if there exist bounded maps `P, Q : Γ → ℓ²(Γ)` with `sup ‖P‖ * sup ‖Q‖ ≤ C` and
`φ (s⁻¹ * t) = ⟪P s, Q t⟫` for all `s, t : Γ`. -/
def HasHerzSchurNormLe {Γ : Type*} [Group Γ] (φ : Γ → ℂ) (C : ℝ) : Prop :=
  ∃ (P Q : Γ → lp (fun _ : Γ => ℂ) 2) (M₁ M₂ : ℝ),
    0 ≤ M₁ ∧ 0 ≤ M₂ ∧ M₁ * M₂ ≤ C ∧
    (∀ s : Γ, ‖P s‖ ≤ M₁) ∧
    (∀ t : Γ, ‖Q t‖ ≤ M₂) ∧
    (∀ s t : Γ, φ (s⁻¹ * t) = inner ℂ (P s) (Q t))

/-- The pairing `∑ g, f g * φ g` of a finitely supported function `f : Γ →₀ ℂ` with `φ : Γ → ℂ`. -/
noncomputable def pair {Γ : Type*} (f : Γ →₀ ℂ) (φ : Γ → ℂ) : ℂ :=
  f.sum (fun g c => c * φ g)

/-- The `Q(Γ)`-norm on finitely supported functions `Γ →₀ ℂ`, dual to the unit ball of
`B₂(Γ) = M₀A(Γ)`. -/
noncomputable def qNorm {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) : ℝ :=
  sSup { r : ℝ | ∃ φ : Γ → ℂ, HasHerzSchurNormLe φ 1 ∧ r = ‖pair f φ‖ }

/-- A discrete group `Γ` has the Haagerup–Kraus Approximation Property (property AP) if there is
a net of finitely supported functions `φᵢ : Γ →₀ ℂ` converging to `1` in the weak* topology
`σ(B₂(Γ), Q(Γ))`, i.e., for every `Q(Γ)`-Cauchy sequence `(fₙ)` representing an element
`w ∈ Q(Γ)`, `w(φᵢ) → w(1)`. -/
def HasPropertyAP (Γ : Type*) [Group Γ] : Prop :=
  ∃ (I : Type) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (_ : Nonempty I)
    (φ : I → (Γ →₀ ℂ)),
    ∀ (f : ℕ → (Γ →₀ ℂ)),
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, qNorm (f m - f n) < ε) →
      Tendsto (fun i : I => limUnder atTop (fun n => pair (f n) (fun g => φ i g)))
        atTop (𝓝 (limUnder atTop (fun n => pair (f n) (fun _ => (1 : ℂ)))))

/-- Does Thompson's group `V` have property AP? -/
theorem main : HasPropertyAP ThompsonV := by
  sorry

end OMA.S_mo_296246
