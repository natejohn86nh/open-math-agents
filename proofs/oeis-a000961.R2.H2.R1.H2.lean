import OMAReductions.R_oeis_a000961_R2_H2_R1

open Finset

/-- Integer form of the Weierstrass product inequality: for positive integers,
`∏ r ≤ ∏ (r - 1) + ∑_r ∏_{q ≠ r} q`. Induction on the finset. -/
theorem OMA.a961_weierstrass_int (T : Finset ℕ) (hT : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have ih' := ih (fun r hr => hT r (Finset.mem_insert_of_mem hr))
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hT p (Finset.mem_insert_self p T)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp,
      Finset.erase_insert hp]
    have hsum : ∑ r ∈ T, ∏ q ∈ (insert p T).erase r, (q : ℤ)
        = (p : ℤ) * ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hpr : p ≠ r := fun h => hp (h ▸ hr)
      rw [Finset.erase_insert_of_ne hpr,
        Finset.prod_insert (fun h => hp (Finset.mem_of_mem_erase h))]
    rw [hsum]
    have hS : 0 ≤ ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) :=
      Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun q _ => by positivity
    have hA : 0 ≤ ∏ r ∈ T, ((r : ℤ) - 1) :=
      Finset.prod_nonneg fun r hr => by
        have := hT r (Finset.mem_insert_of_mem hr); omega
    nlinarith

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hT
  exact OMA.a961_weierstrass_int T fun r hr => (hT r hr).1.one_lt.le
