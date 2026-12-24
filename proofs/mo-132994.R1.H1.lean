import OMAReductions.R_mo_132994_R1

-- Step mo-132994.R1.H1: hypothesis H1 of reduction mo-132994.R1
-- Credit: @natejohn86nh

private lemma liftCoeff_norm_bound (k D : ℕ) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (χ : ℕ → ℂ) (hχ : ∀ d : ℕ, ‖χ d‖ ≤ 1)
    (a : ℕ → ℂ) (C : ℝ) (A : ℕ) (hC : 0 ≤ C)
    (ha : ∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A) (n : ℕ) (hn : 1 ≤ n) :
    ‖OMA.S_mo_132994.liftCoeff k D χ a n‖ ≤
      C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (k + 2 * A) := by
  unfold OMA.S_mo_132994.liftCoeff
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    ‖∑ d ∈ n.divisors, χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D)‖
        ≤ ∑ d ∈ n.divisors, ‖χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (n : ℝ) ^ (k - 1) * (C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          have hq_le : n / d ≤ n := Nat.div_le_self n d
          have hχd : ‖χ d‖ ≤ 1 := hχ d
          have hdk : ‖(d : ℂ) ^ (k - 1)‖ ≤ (n : ℝ) ^ (k - 1) := by
            rw [norm_pow, Complex.norm_natCast]
            exact pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hd_le) (k - 1)
          have ham : ‖a ((n / d) ^ 2 * D)‖ ≤ C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A := by
            have h1 := ha ((n / d) ^ 2 * D)
            refine h1.trans ?_
            gcongr
            have hq_r : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hq_le
            have hq2 : ((n / d : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (n / d)]
            have h1_le_n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) D]
          rw [norm_mul, norm_mul]
          have h0 : 0 ≤ ‖(d : ℂ) ^ (k - 1)‖ := norm_nonneg _
          have h0' : 0 ≤ ‖a ((n / d) ^ 2 * D)‖ := norm_nonneg _
          calc
            ‖χ d‖ * ‖(d : ℂ) ^ (k - 1)‖ * ‖a ((n / d) ^ 2 * D)‖
                ≤ 1 * (n : ℝ) ^ (k - 1) * (C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A) := by
                  gcongr
            _ = (n : ℝ) ^ (k - 1) * (C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A) := by ring
    _ = (n.divisors.card : ℝ) * ((n : ℝ) ^ (k - 1) * (C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n : ℝ) ^ (k - 1) * (C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A)) := by
          have hcard : n.divisors.card ≤ n := by
            have hsub : n.divisors ⊆ Finset.Icc 1 n := by
              intro d hd
              rw [Finset.mem_Icc]
              exact ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
            calc n.divisors.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
              _ = n := by simp
          have hcard_r : (n.divisors.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
          gcongr
    _ = C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (k + 2 * A) := by
          rw [mul_pow, ← pow_mul]
          have hpow : (n : ℝ) * (n : ℝ) ^ (k - 1) = (n : ℝ) ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
          calc
            (n : ℝ) * ((n : ℝ) ^ (k - 1) * (C * (((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A))))
                = C * ((D : ℝ) + 1) ^ A * (((n : ℝ) * (n : ℝ) ^ (k - 1)) * (n : ℝ) ^ (2 * A)) := by
                  ring
            _ = C * ((D : ℝ) + 1) ^ A * ((n : ℝ) ^ k * (n : ℝ) ^ (2 * A)) := by rw [hpow]
            _ = C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (k + 2 * A) := by rw [← pow_add]

private lemma norm_exp_two_pi_I_mul (n : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖ =
      Real.exp (-(2 * Real.pi * z.im) * ((n + 1 : ℕ) : ℝ)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma summable_pow_mul_exp_neg (M : ℕ) (α : ℝ) (hα : 0 < α) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ M * Real.exp (-α * ((n + 1 : ℕ) : ℝ))) := by
  have hr_pos : 0 < Real.exp (-α) := Real.exp_pos _
  have hr_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ M * (Real.exp (-α)) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one M (by rwa [Real.norm_of_nonneg hr_pos.le])
  have h2 := h1.comp_injective (Nat.succ_injective)
  refine h2.congr fun n => ?_
  dsimp [Function.comp]
  rw [← Real.exp_nat_mul]
  congr 2
  ring

theorem OMA.solution : OMA.R_mo_132994_R1.H1 := by
  intro k D hk hD χ _ _ _ hχ L0 a C A hC ha
  have hbound : ∀ n : ℕ, ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖ ≤
      C * ((D : ℝ) + 1) ^ A * ((n + 1 : ℕ) : ℝ) ^ (k + 2 * A) := fun n =>
    liftCoeff_norm_bound k D hk hD χ hχ a C A hC ha (n + 1) (Nat.succ_pos n)
  have hsumm : ∀ z : ℂ, 0 < z.im →
      Summable (fun n : ℕ ↦
        ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖) := by
    intro z hz
    have hα : 0 < 2 * Real.pi * z.im := by positivity
    have hdom : Summable (fun n : ℕ ↦
        (C * ((D : ℝ) + 1) ^ A) *
          (((n + 1 : ℕ) : ℝ) ^ (k + 2 * A) *
            Real.exp (-(2 * Real.pi * z.im) * ((n + 1 : ℕ) : ℝ)))) :=
      (summable_pow_mul_exp_neg (k + 2 * A) (2 * Real.pi * z.im) hα).mul_left _
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hdom
    rw [norm_mul, norm_exp_two_pi_I_mul]
    have hle := hbound n
    have hexp : 0 ≤ Real.exp (-(2 * Real.pi * z.im) * ((n + 1 : ℕ) : ℝ)) := (Real.exp_pos _).le
    calc
      ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖ *
          Real.exp (-(2 * Real.pi * z.im) * ((n + 1 : ℕ) : ℝ))
          ≤ (C * ((D : ℝ) + 1) ^ A * ((n + 1 : ℕ) : ℝ) ^ (k + 2 * A)) *
              Real.exp (-(2 * Real.pi * z.im) * ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = C * ((D : ℝ) + 1) ^ A *
            (((n + 1 : ℕ) : ℝ) ^ (k + 2 * A) *
              Real.exp (-(2 * Real.pi * z.im) * ((n + 1 : ℕ) : ℝ))) := by ring
  refine ⟨hsumm, ?_⟩
  intro x
  have h1_im : (0 : ℝ) < ((x : ℂ) + (1 : ℂ) * Complex.I).im := by simp
  have hsum1 : Summable (fun n : ℕ ↦
      ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖ *
        Real.exp (-(2 * Real.pi) * ((n + 1 : ℕ) : ℝ))) := by
    have h := hsumm ((x : ℂ) + (1 : ℂ) * Complex.I) h1_im
    refine h.congr fun n => ?_
    rw [norm_mul, norm_exp_two_pi_I_mul]
    simp
  let S : ℝ := ∑' n : ℕ, ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖ *
    Real.exp (-(2 * Real.pi) * ((n + 1 : ℕ) : ℝ))
  have htend_tail : Filter.Tendsto
      (fun y : ℝ ↦ ∑' n : ℕ,
        OMA.S_mo_132994.liftCoeff k D χ a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) *
            ((x : ℂ) + (y : ℂ) * Complex.I)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ S * Real.exp (-(2 * Real.pi) * (y - 1))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
      have hy_im : (0 : ℝ) < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simp; linarith
      have hsy := hsumm ((x : ℂ) + (y : ℂ) * Complex.I) hy_im
      calc
        ‖∑' n : ℕ, OMA.S_mo_132994.liftCoeff k D χ a (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) *
              ((x : ℂ) + (y : ℂ) * Complex.I))‖
            ≤ ∑' n : ℕ, ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1) *
                Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) *
                  ((x : ℂ) + (y : ℂ) * Complex.I))‖ :=
              norm_tsum_le_tsum_norm hsy
        _ ≤ ∑' n : ℕ, (‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖ *
                Real.exp (-(2 * Real.pi) * ((n + 1 : ℕ) : ℝ))) *
                Real.exp (-(2 * Real.pi) * (y - 1)) := by
              refine hsy.tsum_le_tsum (fun n => ?_) (hsum1.mul_right _)
              rw [norm_mul, norm_exp_two_pi_I_mul]
              have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
              rw [him]
              rw [mul_assoc (‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖), ← Real.exp_add]
              gcongr
              have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
              have h0 : 0 ≤ (2 * Real.pi) * (y - 1) * (((n + 1 : ℕ) : ℝ) - 1) := by
                have h1 : 0 ≤ y - 1 := by linarith
                have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) - 1 := by linarith
                positivity
              linarith
        _ = S * Real.exp (-(2 * Real.pi) * (y - 1)) := by
              rw [tsum_mul_right]
    · have hlin : Filter.Tendsto (fun y : ℝ ↦ -(2 * Real.pi) * (y - 1))
          Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun y : ℝ ↦ y - 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) h1
      have hexp : Filter.Tendsto (fun y : ℝ ↦ Real.exp (-(2 * Real.pi) * (y - 1)))
          Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul S
  have hadd := htend_tail.const_add ((1 / 2 : ℂ) * L0 * a 0)
  simpa only [OMA.S_mo_132994.shimuraLift, add_zero] using hadd
