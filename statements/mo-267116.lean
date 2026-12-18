import Mathlib

/-!
# Degree of a local cut point in the boundary of a hyperbolic group

Source: https://mathoverflow.net/questions/267116
Credit: @natejohn86nh

The source (David Cohen) asks: suppose `G` is a one-ended word-hyperbolic group and `ξ` is a
(local) cut point of the Gromov boundary `∂G`. Fix any visual metric on `∂G`, let `U(ε, ξ)`
be the connected component of `ξ` inside the ball `B(ε, ξ)`, and let `N(ε, ξ)` be the number
of connected components of `U(ε, ξ) \ {ξ}`. For a fixed `ξ`, as `ε → 0`, is `N(ε, ξ)` bounded?

Modelling choices:
* `cayley S`, `OneEnded S`, `GromovHyperbolic S`, `GeodesicRay S`, `Asymptotic S`, and
  `Boundary S` follow the standard geometric group theory definitions for a finite generating
  set `S : Finset G` with `Subgroup.closure (S : Set G) = ⊤`.
* The Gromov product on `G` based at `1` is `(d(1, x) + d(1, y) - d(x, y)) / 2`, and its
  extension `boundaryGromovProd S ξ η` to distinct boundary points `ξ ≠ η` is the supremum of
  `liminf`s of Gromov products along representative geodesic rays (Bridson–Haefliger III.H.3.15).
* `IsVisualMetric S m` is the standard visual metric condition (Bridson–Haefliger III.H.3.21):
  there exist `a > 1` and `c₁, c₂ > 0` such that
  `c₁ * a ^ (-(ξ | η)) ≤ d(ξ, η) ≤ c₂ * a ^ (-(ξ | η))` for all `ξ ≠ η`.
* `IsLocalCutPoint ξ` states that `ξ` has a connected neighborhood `W` with `W \ {ξ}`
  disconnected; since `∂G` is connected for a one-ended hyperbolic group, every global cut
  point is also a local cut point.
* `U(ε, ξ)` is `connectedComponentIn (Metric.ball ξ ε) ξ` under the visual metric `m`, and
  boundedness of `N(ε, ξ)` as `ε → 0⁺` is expressed via `Cardinal.mk` of
  `ConnectedComponents ↥(U(ε, ξ) \ {ξ})` being bounded by some `M : ℕ` for all sufficiently
  small `ε > 0`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_267116

/-- The Cayley graph of `G` for a finite generating set `S`, with right-multiplication steps
`x ↦ x * s` (`s ∈ S`) and their inverses. -/
def cayley {G : Type*} [Group G] (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = x * s

/-- `G` has one end (with respect to the Cayley graph of `S`). -/
def OneEnded {G : Type*} [Group G] (S : Finset G) : Prop :=
  Infinite G ∧
    ∀ K : Set G, K.Finite → ∃ L : Set G, L.Finite ∧ K ⊆ L ∧
      ∀ x y : ↥(Kᶜ : Set G), x.1 ∉ L → y.1 ∉ L → ((cayley S).induce Kᶜ).Reachable x y

/-- Gromov `δ`-hyperbolicity of the Cayley graph via the 4-point condition. -/
def GromovHyperbolic {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∃ δ : ℕ, ∀ x y z w : G,
    (cayley S).dist x y + (cayley S).dist z w ≤
      max ((cayley S).dist x z + (cayley S).dist y w)
          ((cayley S).dist x w + (cayley S).dist y z) + 2 * δ

/-- A geodesic ray in `cayley S` originating at the identity `1`. -/
def IsGeodesicRay {G : Type*} [Group G] (S : Finset G) (r : ℕ → G) : Prop :=
  r 0 = 1 ∧ ∀ m n : ℕ, (cayley S).edist (r m) (r n) = (Nat.dist m n : ℕ∞)

/-- The type of geodesic rays in `cayley S` originating at `1`. -/
abbrev GeodesicRay {G : Type*} [Group G] (S : Finset G) : Type _ :=
  {r : ℕ → G // IsGeodesicRay S r}

/-- Two geodesic rays are asymptotic if they remain at uniformly bounded distance. -/
def Asymptotic {G : Type*} [Group G] (S : Finset G) (r₁ r₂ : GeodesicRay S) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, (cayley S).edist (r₁.1 n) (r₂.1 n) ≤ C

/-- The asymptotic equivalence relation on geodesic rays. -/
def asymptoticSetoid {G : Type*} [Group G] (S : Finset G) : Setoid (GeodesicRay S) where
  r := Asymptotic S
  iseqv :=
    ⟨fun r => ⟨0, fun n => by simp⟩,
     fun ⟨C, hC⟩ => ⟨C, fun n => by rw [SimpleGraph.edist_comm]; exact hC n⟩,
     fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ => ⟨C₁ + C₂, fun n => by
       calc (cayley S).edist _ _
           ≤ (cayley S).edist _ _ + (cayley S).edist _ _ := SimpleGraph.edist_triangle
         _ ≤ (C₁ : ℕ∞) + (C₂ : ℕ∞) := add_le_add (h₁ n) (h₂ n)
         _ = ((C₁ + C₂ : ℕ) : ℕ∞) := by push_cast; rfl⟩⟩

/-- The Gromov boundary `∂G` of `cayley S`. -/
def Boundary {G : Type*} [Group G] (S : Finset G) : Type _ :=
  Quotient (asymptoticSetoid S)

/-- The Gromov product `(x | y)₁` based at `1` in `cayley S`. -/
noncomputable def gromovProd {G : Type*} [Group G] (S : Finset G) (x y : G) : ℝ :=
  (((cayley S).dist 1 x : ℝ) + ((cayley S).dist 1 y : ℝ) - ((cayley S).dist x y : ℝ)) / 2

/-- The Gromov product `(ξ | η)` of two boundary points, defined as the supremum of `liminf`s
of `(r₁ m | r₂ n)₁` over representative geodesic rays. -/
noncomputable def boundaryGromovProd {G : Type*} [Group G] (S : Finset G)
    (ξ η : Boundary S) : ℝ :=
  sSup {L : ℝ | ∃ r₁ r₂ : GeodesicRay S,
    Quotient.mk (asymptoticSetoid S) r₁ = ξ ∧
    Quotient.mk (asymptoticSetoid S) r₂ = η ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, L - ε ≤ gromovProd S (r₁.1 m) (r₂.1 n)}

/-- A metric `m` on `Boundary S` is a visual metric if there exist `a > 1` and `c₁, c₂ > 0`
with `c₁ * a ^ (-(ξ | η)) ≤ d(ξ, η) ≤ c₂ * a ^ (-(ξ | η))` for all `ξ ≠ η`. -/
def IsVisualMetric {G : Type*} [Group G] (S : Finset G) (m : MetricSpace (Boundary S)) : Prop :=
  ∃ a c₁ c₂ : ℝ, 1 < a ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∀ ξ η : Boundary S, ξ ≠ η →
      c₁ * a ^ (-(boundaryGromovProd S ξ η)) ≤ @dist _ m.toDist ξ η ∧
      @dist _ m.toDist ξ η ≤ c₂ * a ^ (-(boundaryGromovProd S ξ η))

/-- A point `ξ` is a local cut point of a topological space if it has a connected neighborhood
`W` such that `W \ {ξ}` is disconnected. -/
def IsLocalCutPoint {X : Type*} [TopologicalSpace X] (ξ : X) : Prop :=
  ∃ W : Set X, W ∈ nhds ξ ∧ IsPreconnected W ∧ ¬ IsPreconnected (W \ {ξ})

/-- For every one-ended word-hyperbolic group `G`, every visual metric on `∂G`, and every
local cut point `ξ ∈ ∂G`, the number of connected components of `U(ε, ξ) \ {ξ}` (where
`U(ε, ξ)` is the connected component of `ξ` in `B(ε, ξ)`) is bounded as `ε → 0⁺`. -/
theorem main :
    ∀ (G : Type) [Group G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ →
      OneEnded S →
      GromovHyperbolic S →
      ∀ (m : MetricSpace (Boundary S)),
        IsVisualMetric S m →
        letI : MetricSpace (Boundary S) := m
        ∀ ξ : Boundary S,
          IsLocalCutPoint ξ →
          ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ M : ℕ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
            Cardinal.mk (ConnectedComponents ↥(connectedComponentIn (Metric.ball ξ ε) ξ \ {ξ})) ≤
              (M : Cardinal) := by
  sorry

end OMA.S_mo_267116
