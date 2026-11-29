import FormalConjectures.Wikipedia.ThabitNumber

/-! Direct polynomial proof of Thābit ibn Qurra's amicable number rule via `2 ^ (n - 1) = u + 2`. -/

open ArithmeticFunction ThabitNumber Nat

theorem OMA.solution : type_of% @ThabitNumber.thabit_amicable_rule := by
  intro n hn hp hq hr
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ (n - 1) = u + 2 :=
    ⟨_, (Nat.sub_add_cancel (le_self_pow (by omega) 2)).symm⟩
  have h1 : 2 ^ n = 2 * u + 4 := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ', hu]; ring
  have h2 : 9 * 2 ^ (2 * n - 1) - 1 = 18 * u ^ 2 + 72 * u + 71 :=
    Nat.sub_eq_of_eq_add (by rw [show 2 * n - 1 = n + (n - 1) by omega, pow_add, h1, hu]; ring)
  have hp' : thabitNumber (n - 1) = 3 * u + 5 := by simp [thabitNumber, hu]; omega
  have hq' : thabitNumber n = 6 * u + 11 := by simp [thabitNumber, h1]; omega
  have f {a x} (hx : x.Prime) (h : a.Coprime x) : sigma 1 (a * x) = sigma 1 a * (x + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime h, sigma_one_apply x, hx.sum_divisors]
  have c {x} (hx : x.Prime) (h : 2 ≠ x) : (2 ^ n).Coprime x :=
    ((coprime_primes prime_two hx).2 h).pow_left _
  have hs : sigma 1 (2 ^ n) = 4 * u + 7 := by
    rw [sigma_one_apply_prime_pow prime_two, geomSum_eq le_rfl, pow_succ', h1]; omega
  simp only [hp', hq', h2] at hp hq hr ⊢
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [f hq ((c hq (by omega)).mul_left ((coprime_primes hp hq).2 (by omega))),
      f hp (c hp (by omega)), hs, h1]; ring
  · rw [f hr (c hr (by omega)), hs, h1]; ring
  · rw [mul_assoc, h1] at h; nlinarith [mul_left_cancel₀ (by omega : 2 * u + 4 ≠ 0) h]
