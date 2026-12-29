import OMAReductions.R_oeis_a064114_R1

-- Reduction oeis-a064114.R1.H1.R3 of step oeis-a064114.R1.H1
-- Credit: @YutaViriato

namespace OMA.R_oeis_a064114_R1_H1_R3

open Finset OMA.S_oeis_a064114

/- The product formula below follows the unitary-divisor bijection from
   @adammcarter, as used in @Draconna's first reduction of this step.
   We inline the rational factors here. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem unit_factor_cap {n p e : ℕ} (ge : 2 ≤ p) (exp : e ≤ n.factorization p) :
    (1 + ((p : ℚ)^n.factorization p)⁻¹) ≤ 1+((p:ℚ)^e)⁻¹ := by
  have geR : (2:ℚ) ≤ p := by exact_mod_cast ge
  have powLe := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ p) exp
  have pos : 0 < (p : ℚ)^e := by positivity
  have pos' : 0 < (p : ℚ)^n.factorization p := pos.trans_le powLe
  have inv := (inv_le_inv₀ pos' pos).mpr powLe
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem usigma_eq_product {n : ℕ} (pos : 0 < n) :
    usigma n = ∏ p ∈ n.primeFactors, (1+p^n.factorization p) :=
  sum_udiv_eq_prod pos.ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
private theorem denominator_product {n : ℕ} (pos : 0 < n) :
    ∏ p ∈ n.primeFactors,p^n.factorization p=n := by
  rw [← Nat.support_factorization,← Finsupp.prod]
  exact Nat.prod_factorization_pow_eq_self pos.ne'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem unitary_abundance_product {n : ℕ} (pos : 0 < n) :
    (usigma n : ℚ)/(n : ℚ)=(∏ p ∈ n.primeFactors,(1 + ((p : ℚ)^n.factorization p)⁻¹)) := by
  have num := congrArg (fun i : ℕ => (i : ℚ)) (usigma_eq_product pos)
  have den := congrArg (fun i : ℕ => (i : ℚ)) (denominator_product pos)
  push_cast at num den
  rw [num,← den,← prod_div_distrib]
  apply prod_congr rfl
  intro p h
  have pn : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have pnz : (p:ℚ)^n.factorization p≠0 := (pow_pos pn _).ne'
  field_simp
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
theorem two_lt_unit_product {n : ℕ} (pos : 0 < n) (abund : IsUnitaryAbundant n) :
    2 < ∏ p ∈ n.primeFactors,(1 + ((p : ℚ)^n.factorization p)⁻¹) := by
  rw [← unitary_abundance_product pos,lt_div_iff₀ (by exact_mod_cast pos)]
  exact_mod_cast abund

/-- A multiplicative telescope. Skipping odd integers only improves the bound. -/
lemma repeated_tail (S : Finset ℕ) (k : ℕ) (hk : 3 ≤ k)
    (hs : ∀ p ∈ S, k ≤ p ∧ Odd p) :
    (∏ p ∈ S, (1 + ((p : ℚ)^2)⁻¹)) ≤ (2 * (k : ℚ) - 2) / (2 * k - 3) := by
  induction S using Finset.induction_on_min generalizing k with
  | empty =>
    have h : (3:ℚ) ≤ k := by exact_mod_cast hk
    rw [prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | insert p S hmin ih =>
    obtain ⟨hkp, hp⟩ := hs p (mem_insert_self _ _)
    have hrest : ∀ q ∈ S, p + 2 ≤ q ∧ Odd q := by
      intro q hq
      have ho := (hs q (mem_insert_of_mem hq)).2
      have lt := hmin q hq
      exact ⟨by have := Nat.odd_iff.mp hp; have := Nat.odd_iff.mp ho; omega, ho⟩
    have hr := ih (p+2) (by omega) hrest
    push_cast at hr
    have h : (3:ℚ) ≤ k := by exact_mod_cast hk
    have h' : (k:ℚ) ≤ p := by exact_mod_cast hkp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : 0 < 2 * (p:ℚ) - 3 := by linarith
    have hp2 : 0 < 2 * ((p:ℚ)+2) - 3 := by linarith
    rw [prod_insert (fun hx => (lt_irrefl p) (hmin p hx))]
    refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1 + ((p:ℚ)^2)⁻¹)).trans ?_
    apply le_trans (b := (2 * (p:ℚ) - 2) / (2 * p - 3))
    · rw [le_div_iff₀ hp1]
      field_simp
      linarith
    · rw [div_le_div_iff₀ hp1 (by linarith)]
      linarith

lemma factor_pos {n p : ℕ} (h : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact h))

/-- Each prime contributes at most the square factor, with a correction
    (p²+p)/(p²+1) only when it occurs to the first power. -/
lemma separate_simple {n : ℕ} {S : Finset ℕ} (sub : S ⊆ n.primeFactors) :
    (∏ p ∈ S, (1 + ((p : ℚ)^n.factorization p)⁻¹)) ≤
      (∏ p ∈ S, (1 + ((p : ℚ)^2)⁻¹)) *
      ∏ p ∈ S with n.factorization p = 1, (((p:ℚ)^2+p)/(p^2+1:ℚ)) := by
  rw [prod_filter, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro p h
  have ge := (Nat.prime_of_mem_primeFactors (sub h)).two_le
  have pos : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  split_ifs with he
  · rw [he, pow_one]
    apply le_of_eq
    field_simp
  · rw [mul_one]
    have := factor_pos (sub h)
    exact unit_factor_cap ge (by omega)

/- Uniform square envelope, regardless of the number of repeated primes. -/
set_option maxHeartbeats 800000 in
lemma odd_square_bound (S : Finset ℕ) (valid : ∀ p ∈ S, 3 ≤ p ∧ p.Prime) :
    (∏ p ∈ S, (1 + ((p : ℚ)^2)⁻¹)) ≤ 122217/100000 := by
  let A := (Icc 3 58).filter Nat.Prime
  have sub : S ⊆ A ∪ (S \ A) := by
    intro p hp
    by_cases h : p ∈ A
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  have tail := repeated_tail (S \ A) 59 (by decide) (by
    intro p hp
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hl,pr⟩ := valid p h
    refine ⟨?_,pr.odd_of_ne_two (by omega)⟩
    exact Nat.lt_of_not_ge (fun le => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,le⟩,pr⟩)))
  refine (prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
    (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans ?_
  rw [prod_union disjoint_sdiff_self_right]
  refine (mul_le_mul_of_nonneg_left tail (prod_nonneg fun _ _ => by positivity)).trans ?_
  unfold A
  decide +kernel

lemma odd_mass {n : ℕ} (hn : 0 < n) (ho : ¬ 2 ∣ n) (ha : IsUnitaryAbundant n) :
    4091/2500 < ∏ p ∈ n.primeFactors with n.factorization p = 1, (((p:ℚ)^2+p)/(p^2+1:ℚ)) := by
  have cap := odd_square_bound n.primeFactors (by
    intro p h
    have pr := Nat.prime_of_mem_primeFactors h
    have ne : p ≠ 2 := fun e => ho (e ▸ Nat.dvd_of_mem_primeFactors h)
    have := pr.two_le
    exact ⟨by omega,pr⟩)
  have lower := (two_lt_unit_product hn ha).trans_le
    (separate_simple (show n.primeFactors ⊆ n.primeFactors from Subset.rfl))
  by_contra! hsmall
  have upper := mul_le_mul cap hsmall (prod_nonneg fun _ _ => by positivity) (by norm_num)
  exact (lower.trans_le upper).not_ge (by norm_num)

/-- Allow exceptional corrections at 3, 5 and 7. Charge every other prime at c. -/
lemma cap_four (T : Finset ℕ) (hc : T.card ≤ 4) (c : ℚ) (hc1 : 1 ≤ c)
    (bound : ∀ p ∈ T, p ≠ 3 → p ≠ 5 → p ≠ 7 → ((p:ℚ)^2+p)/(p^2+1:ℚ) ≤ c) :
    (∏ p ∈ T, (((p:ℚ)^2+p)/(p^2+1:ℚ))) ≤
      c^4 * (if 3 ∈ T then (6/5)/c else 1) * (if 5 ∈ T then (15/13)/c else 1) *
        (if 7 ∈ T then (28/25)/c else 1) := by
  have pos : 0 < c := by linarith
  calc
    _ ≤ ∏ p ∈ T, c * (if p = 3 then (6/5)/c else 1) * (if p = 5 then (15/13)/c else 1) *
          (if p = 7 then (28/25)/c else 1) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      by_cases h3 : p = 3
      · subst p
        norm_num [mul_div_cancel₀ _ pos.ne']
      by_cases h5 : p = 5
      · subst p
        norm_num [mul_div_cancel₀ _ pos.ne']
      by_cases h7 : p = 7
      · subst p
        norm_num [mul_div_cancel₀ _ pos.ne']
      simpa only [if_neg h3, if_neg h5, if_neg h7, mul_one] using bound p hp h3 h5 h7
    _ ≤ _ := by
      simp only [prod_mul_distrib, prod_const, prod_ite_eq']
      apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
      apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
      apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
      exact pow_le_pow_right₀ hc1 hc

lemma classify_four (T : Finset ℕ) (valid : ∀ p ∈ T, 3 ≤ p ∧ p.Prime)
    (hc : T.card ≤ 4)
    (hm : 4091/2500 < ∏ p ∈ T, (((p:ℚ)^2+p)/(p^2+1:ℚ))) :
    T = {3,5,7,11} ∨ T = {3,5,7,13} := by
  have floor (p : ℕ) (h : p ∈ T) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) :
      11 ≤ p := by
    obtain ⟨hl,pr⟩ := valid p h
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    have ne9 : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ pr)
    omega
  have cap := hm.trans_le (cap_four T hc (66/61) (by norm_num) (by
    intro p h a b d
    have big : (11:ℚ) ≤ p := by exact_mod_cast floor p h a b d
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((p:ℚ)-11)]))
  have small : 3 ∈ T ∧ 5 ∈ T ∧ 7 ∈ T := by
    by_cases h3 : 3 ∈ T <;> by_cases h5 : 5 ∈ T <;> by_cases h7 : 7 ∈ T <;>
      norm_num [h3,h5,h7] at cap
    exact ⟨h3,h5,h7⟩
  obtain ⟨h3,h5,h7⟩ := small
  by_cases h11 : 11 ∈ T
  · left
    symm
    apply eq_of_subset_of_card_le _ (by simpa using hc)
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff,h3,h5,h7,h11]
  by_cases h13 : 13 ∈ T
  · right
    symm
    apply eq_of_subset_of_card_le _ (by simpa using hc)
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff,h3,h5,h7,h13]
  have final := hm.trans_le (cap_four T hc (153/145) (by norm_num) (by
    intro p h a b d
    have lo := floor p h a b d
    have pr := (valid p h).2
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    have ne11 : p ≠ 11 := fun e => h11 (e ▸ h)
    have ne13 : p ≠ 13 := fun e => h13 (e ▸ h)
    have ne15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ pr)
    have big : (17:ℚ) ≤ p := by exact_mod_cast (show 17 ≤ p by omega)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((p:ℚ)-17)]))
  norm_num [h3,h5,h7] at final

/-- For any number of repeated primes, only two possibilities remain
    when at most four primes have exponent one. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    let T := n.primeFactors.filter (fun p => n.factorization p = 1)
    (T = {3,5,7,11} ∨ T = {3,5,7,13}) →
    ∃ s ⊆ (unitaryDivisors n).erase n, ∑ d ∈ s, d = usigma n - 2*n

/-- At least five different primes occur to exponent one. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ (n.primeFactors.filter (fun p => n.factorization p = 1)).card →
    ∃ s ⊆ (unitaryDivisors n).erase n, ∑ d ∈ s, d = usigma n - 2*n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1.H1 := by
  intro sparse dense n hn ho ha primitive
  let T := n.primeFactors.filter (fun p => n.factorization p = 1)
  have ex : ∃ s ⊆ (unitaryDivisors n).erase n, ∑ d ∈ s, d = usigma n - 2*n := by
    by_cases small : T.card ≤ 4
    · have valid : ∀ p ∈ T, 3 ≤ p ∧ p.Prime := by
        intro p h
        have m := (mem_filter.mp h).1
        have pr := Nat.prime_of_mem_primeFactors m
        have ne : p ≠ 2 := fun e => ho (e ▸ Nat.dvd_of_mem_primeFactors m)
        have := pr.two_le
        exact ⟨by omega,pr⟩
      exact sparse n hn ho ha primitive (classify_four T valid small (odd_mass hn ho ha))
    · exact dense n hn ho ha primitive (show 5 ≤ T.card by omega)
  obtain ⟨s,sub,total⟩ := ex
  have self : n ∈ unitaryDivisors n :=
    mem_filter.mpr ⟨Nat.mem_divisors_self n hn.ne', by simp [Nat.div_self hn]⟩
  refine ⟨(unitaryDivisors n).erase n \ s, ?_, ?_⟩
  · intro d hd
    obtain ⟨ne,mem⟩ := mem_erase.mp (mem_sdiff.mp hd).1
    have le := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (mem_filter.mp mem).1)
    exact mem_filter.mpr ⟨mem, lt_of_le_of_ne le ne⟩
  · have all := sum_erase_add (unitaryDivisors n) id self
    change (∑ d ∈ (unitaryDivisors n).erase n, d) + n = usigma n at all
    rw [← sum_sdiff sub, total] at all
    unfold IsUnitaryAbundant at ha
    omega

end OMA.R_oeis_a064114_R1_H1_R3
