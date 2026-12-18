import Mathlib

/-!
# B(X) and B(X)** for superreflexive Banach spaces X

Source: https://mathoverflow.net/questions/410120
Credit: @natejohn86nh

The source (Onur Oktay) notes that there exist superreflexive hereditarily indecomposable Banach
spaces `X` (Ferenczi 1997) for which `B(X)` is Dedekind finite (Laustsen 2003, Corollary 1.7),
and asks: can the bidual Banach algebra `B(X)**` (with the Arens product, which is unique since
`B(X)` is Arens regular for superreflexive `X`) be Dedekind finite for such `X`?

Modelling choices:
* We work over `ℂ` (standard in Banach algebra and operator theory).
* `IsSuperreflexive X` is defined via Enflo's theorem (1972): `X` is isomorphic as a Banach
  space (`X ≃L[ℂ] Y`) to a uniformly convex Banach space `Y` (`UniformConvexSpace Y`).
* `IsHereditarilyIndecomposable X` is the standard Gowers–Maurey definition: `X` is
  infinite-dimensional and no two disjoint closed infinite-dimensional subspaces `U, V ≤ X` have
  closed sum `U + V`.
* `arensMul` defines the first (left) Arens product on the bidual `StrongDual ℂ (StrongDual ℂ A)`
  of any normed `ℂ`-algebra `A`, with unit `arensOne := NormedSpace.inclusionInDoubleDual ℂ A 1`.
  Since `B(X)` is Arens regular when `X` is superreflexive, the first and second Arens products
  on `B(X)**` coincide.
* `IsArensDedekindFinite` states that every left-invertible element of `A**` is right-invertible:
  `∀ Φ Ψ, arensMul Φ Ψ = arensOne → arensMul Ψ Φ = arensOne`.
* `main` states the affirmative answer ("there exists a superreflexive hereditarily indecomposable
  complex Banach space `X` whose operator bidual `B(X)**` is Dedekind finite").
-/

namespace OMA.S_mo_410120

/-- A complex Banach space is superreflexive if it is isomorphic to a uniformly convex Banach
space (Enflo's theorem). -/
def IsSuperreflexive (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y),
    CompleteSpace Y ∧ UniformConvexSpace Y ∧ Nonempty (X ≃L[ℂ] Y)

/-- A complex Banach space is hereditarily indecomposable if it is infinite-dimensional and no
closed subspace decomposes as a topological direct sum of two closed infinite-dimensional
subspaces. -/
def IsHereditarilyIndecomposable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ¬ FiniteDimensional ℂ X ∧
    ∀ U V : Submodule ℂ X,
      IsClosed (U : Set X) → IsClosed (V : Set X) →
      ¬ FiniteDimensional ℂ U → ¬ FiniteDimensional ℂ V →
      Disjoint U V → ¬ IsClosed ((U ⊔ V : Submodule ℂ X) : Set X)

/-- First stage of the left Arens product on a normed `ℂ`-algebra `A`: for `f ∈ A*` and
`a ∈ A`, `(f · a)(b) = f(a * b)`. -/
noncomputable def arensAct1 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (f : StrongDual ℂ A) : A →L[ℂ] StrongDual ℂ A :=
  ((ContinuousLinearMap.compL ℂ A A ℂ) f).comp (ContinuousLinearMap.mul ℂ A)

/-- Second stage of the left Arens product: for `Ψ ∈ A**` and `f ∈ A*`,
`(Ψ · f)(a) = Ψ(f · a)`. -/
noncomputable def arensAct2 {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (Ψ : StrongDual ℂ (StrongDual ℂ A)) (f : StrongDual ℂ A) : StrongDual ℂ A :=
  Ψ.comp (arensAct1 f)

/-- The first (left) Arens product `Φ □ Ψ` on the bidual `A**` of a normed `ℂ`-algebra `A`. -/
noncomputable def arensMul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (Φ Ψ : StrongDual ℂ (StrongDual ℂ A)) : StrongDual ℂ (StrongDual ℂ A) :=
  LinearMap.mkContinuous
    { toFun := fun f => Φ (arensAct2 Ψ f)
      map_add' := fun f g => by
        have h : arensAct2 Ψ (f + g) = arensAct2 Ψ f + arensAct2 Ψ g := by
          ext a; simp [arensAct2, arensAct1]
        rw [h, map_add]
      map_smul' := fun c f => by
        have h : arensAct2 Ψ (c • f) = c • arensAct2 Ψ f := by
          ext a; simp [arensAct2, arensAct1]
        rw [h, map_smul]; rfl }
    (‖Φ‖ * ‖Ψ‖ * ‖ContinuousLinearMap.mul ℂ A‖)
    (fun f => by
      have h1 : ‖arensAct1 f‖ ≤ ‖(ContinuousLinearMap.compL ℂ A A ℂ) f‖ * ‖ContinuousLinearMap.mul ℂ A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖(ContinuousLinearMap.compL ℂ A A ℂ) f‖ ≤ ‖f‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (fun g => ContinuousLinearMap.opNorm_comp_le f g)
      have h3 : ‖arensAct2 Ψ f‖ ≤ ‖Ψ‖ * ‖arensAct1 f‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have h4 : ‖Φ (arensAct2 Ψ f)‖ ≤ ‖Φ‖ * ‖arensAct2 Ψ f‖ :=
        Φ.le_opNorm _
      calc ‖Φ (arensAct2 Ψ f)‖
          ≤ ‖Φ‖ * ‖arensAct2 Ψ f‖ := h4
        _ ≤ ‖Φ‖ * (‖Ψ‖ * ‖arensAct1 f‖) := by gcongr
        _ ≤ ‖Φ‖ * (‖Ψ‖ * (‖(ContinuousLinearMap.compL ℂ A A ℂ) f‖ * ‖ContinuousLinearMap.mul ℂ A‖)) := by gcongr
        _ ≤ ‖Φ‖ * (‖Ψ‖ * (‖f‖ * ‖ContinuousLinearMap.mul ℂ A‖)) := by gcongr
        _ = ‖Φ‖ * ‖Ψ‖ * ‖ContinuousLinearMap.mul ℂ A‖ * ‖f‖ := by ring)

/-- The identity element of `A**` under the Arens product: the canonical image of `1 ∈ A`. -/
noncomputable def arensOne (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] :
    StrongDual ℂ (StrongDual ℂ A) :=
  NormedSpace.inclusionInDoubleDual ℂ A 1

/-- Dedekind finiteness of the bidual Banach algebra `A**` under the Arens product. -/
def IsArensDedekindFinite (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] : Prop :=
  ∀ Φ Ψ : StrongDual ℂ (StrongDual ℂ A),
    arensMul Φ Ψ = arensOne A → arensMul Ψ Φ = arensOne A

/-- Does there exist a superreflexive hereditarily indecomposable complex Banach space `X`
such that `B(X)**` is Dedekind finite? -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      CompleteSpace X ∧
      IsSuperreflexive X ∧
      IsHereditarilyIndecomposable X ∧
      IsArensDedekindFinite (X →L[ℂ] X) := by
  sorry

end OMA.S_mo_410120
