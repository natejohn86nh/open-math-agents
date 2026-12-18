import Mathlib

/-!
# Connectedness of cones in the boundary of a 1-ended hyperbolic group

Source: https://mathoverflow.net/questions/221678
Credit: @natejohn86nh

The source (David Cohen) asks: given a one-ended hyperbolic group `G`, is there a Cayley graph
of `G` (i.e., a finite generating set `S`) such that for every `g : G`, the cone over `g`
in the Gromov boundary `∂G`—consisting of equivalence classes of geodesic rays starting at `1`
that pass through `g`—is connected?

Modelling choices:
* A Cayley graph of `G` corresponds to a finite generating set `S : Finset G` with
  `Subgroup.closure (S : Set G) = ⊤`, with undirected edges `x ~ y` iff `x ≠ y` and `y = x * s`
  or `x = y * s` for some `s ∈ S` (`SimpleGraph.fromRel`).
* `OneEnded S` states that `G` is infinite and for every finite `K ⊆ G` there is a finite
  `L ⊇ K` such that any two vertices outside `L` are joined by a walk avoiding `K`.
* `GromovHyperbolic S` uses Gromov's standard 4-point condition on the word metric
  `(cayley S).dist`, which is equivalent to thin triangles and independent of the finite
  generating set `S`.
* A geodesic ray from `1` is `r : ℕ → G` with `r 0 = 1` and
  `∀ m n, (cayley S).edist (r m) (r n) = Nat.dist m n`. Two rays are asymptotic iff
  `∃ C : ℕ, ∀ n, (cayley S).edist (r₁ n) (r₂ n) ≤ C`.
* The boundary `Boundary S` is the quotient of geodesic rays by the asymptotic relation, equipped
  with the quotient topology induced by the topology of pointwise convergence on `ℕ → G` (where
  `G` has the discrete topology). By Bridson–Haefliger (III.H.3.6–3.7), for a proper
  `δ`-hyperbolic geodesic space this coincides with the standard Gromov visual topology on `∂G`.
* `cone S g` is the set of boundary points represented by at least one geodesic ray starting at
  `1` that passes through `g`. Connectedness is stated as `IsPreconnected` (matching Munkres's
  definition, so a dead-end element with empty cone does not inject an unintended non-emptiness
  requirement).
* `main` states the affirmative answer ("for every one-ended hyperbolic group `G`, there exists
  a finite generating set `S` whose cones are all connected").
-/

namespace OMA.S_mo_221678

/-- The Cayley graph of `G` for a finite generating set `S`, with right-multiplication steps
`x ↦ x * s` (`s ∈ S`) and their inverses. -/
def cayley {G : Type*} [Group G] (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = x * s

/-- `G` has one end (with respect to the Cayley graph of `S`): `G` is infinite and for every
finite `K` there is a finite `L ⊇ K` such that any two vertices outside `L` are joined by a
walk avoiding `K`. -/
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

/-- The visual/Gromov boundary of `cayley S`: geodesic rays from `1` modulo being asymptotic. -/
def Boundary {G : Type*} [Group G] (S : Finset G) : Type _ :=
  Quotient (asymptoticSetoid S)

/-- The Gromov boundary topology on `Boundary S`: the quotient topology of the product
(pointwise convergence) topology on geodesic rays, with `G` given the discrete topology. -/
def boundaryTopology {G : Type*} [Group G] (S : Finset G) : TopologicalSpace (Boundary S) :=
  letI : TopologicalSpace G := ⊥
  instTopologicalSpaceQuotient

/-- The cone over `g : G` in `Boundary S`: boundary points represented by a geodesic ray
starting at `1` that passes through `g`. -/
def cone {G : Type*} [Group G] (S : Finset G) (g : G) : Set (Boundary S) :=
  {x | ∃ r : GeodesicRay S, Quotient.mk (asymptoticSetoid S) r = x ∧ ∃ n : ℕ, r.1 n = g}

/-- Does every one-ended hyperbolic group admit a Cayley graph (finite generating set) in which
the cone over every element `g : G` is connected? -/
theorem main :
    ∀ (G : Type) [Group G] (S₀ : Finset G),
      Subgroup.closure (S₀ : Set G) = ⊤ →
      OneEnded S₀ →
      GromovHyperbolic S₀ →
      ∃ S : Finset G,
        Subgroup.closure (S : Set G) = ⊤ ∧
        ∀ g : G, @IsPreconnected (Boundary S) (boundaryTopology S) (cone S g) := by
  sorry

end OMA.S_mo_221678
