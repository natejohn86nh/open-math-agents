import Mathlib

/-!
# For a group with one end does the property of connected spheres follow?

Source: https://mathoverflow.net/questions/101284
Credit: @natejohn86nh

The source (Olga) considers a finitely generated group `G` with generators `g₁, …, gₙ`, the
word length, and the classical definition of one end: for every compact `K` there is a compact
`L ⊇ K` such that any two points outside `L` are joined by a path avoiding `K`. For a one-ended
group, `(B_R)ᶜ_∞` is the unique unbounded component of the complement of the ball `B_R`. The group
has the *property of connected spheres* if there is `C > 0` such that for every ball `B_R`, any two
points `x, y` of the "fiber" `(B_R)ᶜ_∞ ∩ B_{R+C}` are joined by a path `x = g y`, `g` a word in
the generators, all of whose steps stay in the fiber. The question: does every group with one end
have the property of connected spheres? `main` states the affirmative answer (so a disproof
of `main` answers "no").

Modelling choices:
* The generators are a finite set `S : Finset G` with `Subgroup.closure S = ⊤`. Words use the
  generators and their inverses (the usual word length). Following the source (`x = g y`), a step
  multiplies on the left by a generator: `cayley S` is the simple graph on `G` with `x ~ y` iff
  `x ≠ y` and `y = s * x` or `x = s * y` for some `s ∈ S` (`SimpleGraph.fromRel`). Paths in the
  group are walks in this graph, and `SimpleGraph.dist 1 g` is the word length of `g`.
* Balls are centred at the identity, `B_R = {g | |g| ≤ R}`. With left steps the word metric is
  right-invariant, so every ball is the image of one of these under an isometry; this loses nothing.
* The source's topological definition of one end is applied to the Cayley graph, with "compact"
  read as "finite" and paths as walks; we add `Infinite G` because a finite group has zero ends,
  not one (for a finite group the source's condition holds vacuously). For connected locally
  finite graphs this is the usual notion of exactly one end.
* `R` and `C` are natural numbers with `C ≥ 1`. Distances are integers, and one checks that
  allowing real `R ≥ 0` and real `C > 0` gives an equivalent property.
* `(B_R)ᶜ_∞` is read as the set of vertices outside `B_R` whose connected component in the
  subgraph induced on the complement of `B_R` is infinite. "Unbounded" and "infinite" agree here
  because balls are finite.
-/

namespace OMA.S_mo_101284

/-- The Cayley graph of `G` for the generating set `S`, with steps `x ↦ s * x` (`s ∈ S`) and
their inverses. -/
def cayley {G : Type*} [Group G] (S : Finset G) : SimpleGraph G :=
  SimpleGraph.fromRel fun x y => ∃ s ∈ S, y = s * x

/-- The source's definition of "one end", for the Cayley graph: `G` is infinite and for every
finite `K` there is a finite `L ⊇ K` such that any two vertices outside `L` are joined by a path
avoiding `K`. -/
def OneEnded {G : Type*} [Group G] (S : Finset G) : Prop :=
  Infinite G ∧
    ∀ K : Set G, K.Finite → ∃ L : Set G, L.Finite ∧ K ⊆ L ∧
      ∀ x y : ↥(Kᶜ : Set G), x.1 ∉ L → y.1 ∉ L → ((cayley S).induce Kᶜ).Reachable x y

/-- The ball `B_R = {g | |g| ≤ R}` of the word metric, centred at the identity. -/
def ball {G : Type*} [Group G] (S : Finset G) (R : ℕ) : Set G :=
  {g | (cayley S).dist 1 g ≤ R}

/-- `(B_R)ᶜ_∞`: the vertices outside `B_R` whose component in the subgraph induced on the
complement of `B_R` is infinite. -/
def unboundedPart {G : Type*} [Group G] (S : Finset G) (R : ℕ) : Set G :=
  {x | ∃ hx : x ∈ (ball S R)ᶜ,
    {y : ↥(ball S R)ᶜ | ((cayley S).induce (ball S R)ᶜ).Reachable ⟨x, hx⟩ y}.Infinite}

/-- The fiber `(B_R)ᶜ_∞ ∩ B_{R+C}` between the spheres. -/
def fiber {G : Type*} [Group G] (S : Finset G) (R C : ℕ) : Set G :=
  unboundedPart S R ∩ ball S (R + C)

/-- The property of connected spheres: for some `C > 0` and every `R`, any two points of the
fiber `(B_R)ᶜ_∞ ∩ B_{R+C}` are joined by a path all of whose steps stay in the fiber. -/
def ConnectedSpheres {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ R : ℕ, ∀ x y : ↥(fiber S R C), ((cayley S).induce (fiber S R C)).Reachable x y

/-- Every finitely generated group with one end has the property of connected spheres
(for the given finite generating set). -/
theorem main :
    ∀ (G : Type) [Group G] (S : Finset G),
      Subgroup.closure (S : Set G) = ⊤ → OneEnded S → ConnectedSpheres S := by
  sorry

end OMA.S_mo_101284
