import OMAReductions.R_oeis_a064114_R1

-- Reduction oeis-a064114.R1.H2.R2 of step oeis-a064114.R1.H2
-- Credit: @YutaViriato

namespace OMA.R_oeis_a064114_R1_H2_R2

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a064114.R1.H2.R1.lean (via LTS Wiki)
private theorem primitive_no_six_forces {n : ℕ} (pos : 0 < n) (twoMem : 2∈n.primeFactors)
    (threeMem : 3∈n.primeFactors) (noSix : 6∉unitaryDivisors n)
    (one : n.factorization 2=1) : n.factorization 3≠1 := by
  intro three
  have sub : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact twoMem
    · exact threeMem
  have div := ppart_mem_udiv pos.ne' sub
  change (∏ p∈({2,3} : Finset ℕ),p^n.factorization p) ∈ unitaryDivisors n at div
  have identity : (∏ p∈({2,3} : Finset ℕ),p^n.factorization p)=6 := by
    rw [prod_insert (by decide : 2∉({3} : Finset ℕ)),prod_singleton,one,three]
    decide
  rw [identity] at div
  exact noSix div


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

lemma square_product (S : Finset ℕ) (hs : ∀ p ∈ S, 7 ≤ p ∧ p.Prime) :
    (∏ p ∈ S, (1 + ((p : ℚ)^2)⁻¹)) ≤ 50/49 * (122/121) * (170/169) * (32/31) := by
  let A : Finset ℕ := {7, 11, 13}
  have sub : S ⊆ A ∪ (S \ A) := by
    intro p hp
    by_cases h : p ∈ A
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  have tail := repeated_tail (S \ A) 17 (by decide) (by
    intro p hp
    obtain ⟨h,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hl,pr⟩ := hs p h
    have odd := pr.odd_of_ne_two (by omega)
    refine ⟨?_,odd⟩
    have := Nat.odd_iff.mp odd
    have ne9 : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ pr)
    have ne15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ pr)
    simp only [A, mem_insert, mem_singleton] at hn
    omega)
  refine (prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
    (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans ?_
  rw [prod_union disjoint_sdiff_self_right]
  refine (mul_le_mul_of_nonneg_left tail (prod_nonneg fun _ _ => by positivity)).trans ?_
  norm_num [A, prod_insert]

lemma factor_pos {n p : ℕ} (h : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact h))

/-- The contributions of 2 and 3 together are at most 5/3, since 6 is not unitary. -/
lemma remove_small {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) (h6 : 6 ∉ unitaryDivisors n) :
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ)^n.factorization p)⁻¹)) ≤
      5/3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ)^n.factorization p)⁻¹) := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hn.ne'⟩
  have a := factor_pos two
  have u := unit_factor_cap (by decide : 2 ≤ 2) a
  rw [← mul_prod_erase _ _ two]
  by_cases three : 3 ∈ n.primeFactors.erase 2
  · have m := mem_of_mem_erase three
    have b := factor_pos m
    rw [← mul_prod_erase _ _ three, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
    by_cases one : n.factorization 2 = 1
    · have h := primitive_no_six_forces hn two m h6 one
      have v := unit_factor_cap (by decide : 2 ≤ 3) (by omega : 2 ≤ n.factorization 3)
      exact (mul_le_mul u v (by positivity) (by positivity)).trans (by norm_num)
    · have v := unit_factor_cap (by decide : 2 ≤ 3) b
      have w := unit_factor_cap (by decide : 2 ≤ 2) (by omega : 2 ≤ n.factorization 2)
      exact (mul_le_mul w v (by positivity) (by positivity)).trans (by norm_num)
  · rw [erase_eq_of_notMem three]
    exact mul_le_mul_of_nonneg_right (u.trans (by norm_num)) (prod_nonneg fun _ _ => by positivity)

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

lemma large_prime {n p : ℕ} (h5 : ¬ 5 ∣ n)
    (h : p ∈ (n.primeFactors.erase 2).erase 3) : 7 ≤ p ∧ p.Prime := by
  obtain ⟨ne3,h⟩ := mem_erase.mp h
  obtain ⟨ne2,h⟩ := mem_erase.mp h
  have pr := Nat.prime_of_mem_primeFactors h
  have ne5 : p ≠ 5 := fun e => h5 (e ▸ Nat.dvd_of_mem_primeFactors h)
  have := Nat.odd_iff.mp (pr.odd_of_ne_two ne2)
  have := pr.two_le
  exact ⟨by omega,pr⟩

lemma simple_mass {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) (h5 : ¬ 5 ∣ n)
    (h6 : 6 ∉ unitaryDivisors n) (ha : IsUnitaryAbundant n) :
    702/625 < ∏ p ∈ (n.primeFactors.erase 2).erase 3 with n.factorization p = 1,
      (((p:ℚ)^2+p)/(p^2+1:ℚ)) := by
  let S := (n.primeFactors.erase 2).erase 3
  have sub : S ⊆ n.primeFactors := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have cap := square_product S (fun _ h => large_prime h5 h)
  have lower := (two_lt_unit_product hn ha).trans_le (remove_small hn he h6)
  have h := lower.trans_le (mul_le_mul_of_nonneg_left (separate_simple sub) (by norm_num))
  by_contra! hsmall
  have upper := mul_le_mul cap hsmall (prod_nonneg fun _ _ => by positivity) (by norm_num)
  exact (h.trans_le (mul_le_mul_of_nonneg_left upper (by norm_num))).not_ge (by norm_num)

lemma correction_bound {p : ℕ} (hp : 7 ≤ p) :
    ((p:ℚ)^2+p)/(p^2+1:ℚ) ≤ 28/25 := by
  have h : (7:ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((p:ℚ) - 7)]

lemma sparse_simple (T : Finset ℕ) (valid : ∀ p ∈ T, 7 ≤ p ∧ p.Prime)
    (mass : 702/625 < ∏ p ∈ T, (((p:ℚ)^2+p)/(p^2+1:ℚ))) (hc : T.card ≤ 2) :
    T.card = 2 ∧ (∀ p ∈ T, p < 350) ∧ ∃ p ∈ T, p ≤ 13 := by
  have bound (U : Finset ℕ) (hu : U ⊆ T) (small : U.card ≤ 1) :
      (∏ p ∈ U, (((p:ℚ)^2+p)/(p^2+1:ℚ))) ≤ 28/25 := by
    calc
      _ ≤ ∏ _p ∈ U, (28/25 : ℚ) := prod_le_prod (fun _ _ => by positivity)
        (fun p h => correction_bound (valid p (hu h)).1)
      _ ≤ _ := by
        rw [prod_const]
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 28/25) small
  have two : T.card = 2 := by
    by_contra h
    exact (mass.trans_le (bound T (by exact Subset.rfl) (by omega))).not_ge (by norm_num)
  refine ⟨two,?_,?_⟩
  · intro p hp
    by_contra! ge
    have big : (350:ℚ) ≤ p := by exact_mod_cast ge
    have single : ((p:ℚ)^2+p)/(p^2+1:ℚ) ≤ 351/350 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((p:ℚ)-350)]
    rw [← mul_prod_erase _ _ hp] at mass
    have rest := bound (T.erase p) (erase_subset _ _) (by rw [card_erase_of_mem hp,two])
    exact (mass.trans_le (mul_le_mul single rest (prod_nonneg fun _ _ => by positivity)
      (by norm_num))).not_ge (by norm_num)
  · by_contra! large
    have cap : (∏ p ∈ T, (((p:ℚ)^2+p)/(p^2+1:ℚ))) ≤ ∏ _p ∈ T, (18/17:ℚ) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have pr := (valid p hp).2
      have lo := large p hp
      have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
      have ne15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ pr)
      have big : (17:ℚ) ≤ p := by exact_mod_cast (show 17 ≤ p by omega)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((p:ℚ)-17)]
    rw [prod_const, two] at cap
    exact (mass.trans_le cap).not_ge (by norm_num)

/-- Exactly two large primes occur to exponent one. Their possible pairs
    are bounded independently of the size and number of the other powers. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    let T := ((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p = 1)
    T.card = 2 → (∀ p ∈ T, p < 350) → (∃ p ∈ T, p ≤ 13) →
    ∃ s ⊆ (unitaryDivisors n).erase n, ∑ d ∈ s, d = usigma n - 2*n

/-- At least three primes above 5 occur to exponent one. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n → IsUnitaryAbundant n →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    3 ≤ (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p = 1)).card →
    ∃ s ⊆ (unitaryDivisors n).erase n, ∑ d ∈ s, d = usigma n - 2*n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1.H2 := by
  intro sparse dense n hn he h5 h6 ha primitive
  let T := ((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p = 1)
  have ex : ∃ s ⊆ (unitaryDivisors n).erase n, ∑ d ∈ s, d = usigma n - 2*n := by
    by_cases small : T.card ≤ 2
    · have valid : ∀ p ∈ T, 7 ≤ p ∧ p.Prime :=
        fun _ h => large_prime h5 (mem_filter.mp h).1
      obtain ⟨two,cap,low⟩ := sparse_simple T valid (simple_mass hn he h5 h6 ha) small
      exact sparse n hn he h5 h6 ha primitive two cap low
    · exact dense n hn he h5 h6 ha primitive (show 3 ≤ T.card by omega)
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

end OMA.R_oeis_a064114_R1_H2_R2
