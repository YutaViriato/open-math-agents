import OMAStatements.S_oeis_a023900
import Mathlib

-- Source: https://oeis.org/A023900
-- Credit: @Heart-galaxy

open Finset ArithmeticFunction

namespace A023900

open OMA.S_oeis_a023900

lemma total (q : ℕ) : ∑ i ∈ Icc 1 (2 * q + 1), term (2 * q + 1) i = -1 := by
  have hmin : ∀ q, ∑ k ∈ range (2 * q + 1), min (k + 1) (2 * q - k) = q * (q + 1) := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ']
      have h : ∀ k ∈ range (2 * q + 1),
          min (k + 1 + 1) (2 * (q + 1) - (k + 1)) = min (k + 1) (2 * q - k) + 1 := fun k hk => by
        have := mem_range.mp hk; omega
      rw [sum_congr rfl h, sum_add_distrib, ih, sum_const, card_range, smul_eq_mul]
      have m1 : min (0 + 1) (2 * (q + 1) - 0) = 1 := by omega
      have m2 : min (2 * q + 1 + 1 + 1) (2 * (q + 1) - (2 * q + 1 + 1)) = 0 := by omega
      rw [m1, m2]; ring
  have hI : Icc 1 (2 * q + 1) = (range (2 * q + 1)).image (· + 1) := by
    ext i; simp only [mem_Icc, mem_image, mem_range]
    exact ⟨fun h => ⟨i - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  rw [hI, sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
  have h : ∀ k ∈ range (2 * q + 1), term (2 * q + 1) (k + 1) =
      4 * ((min (k + 1) (2 * q - k) : ℕ) : ℤ) - (2 * (q : ℤ) + 1) := fun k _ => by
    unfold term; rw [show 2 * q + 1 - (k + 1) = 2 * q - k by omega]; push_cast; ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hmin, sum_const, card_range]
  simp only [nsmul_eq_mul]; push_cast; ring

lemma coprime_sum (m : ℕ) (hodd : Odd m) :
    ∑ i ∈ (Icc 1 m).filter (fun i => i.gcd m = 1), term m i = -(a m) := by
  have hm := hodd.pos
  have hmu (g : ℕ) : ∑ d ∈ g.divisors, (moebius d : ℤ) = if g = 1 then 1 else 0 := by
    have h := congrArg (fun F : ArithmeticFunction ℤ => F g) moebius_mul_coe_zeta
    simpa only [coe_mul_zeta_apply, one_apply] using h
  have step1 : ∀ i ∈ Icc 1 m, (if i.gcd m = 1 then term m i else 0) =
      ∑ d ∈ m.divisors, if d ∣ i then moebius d * term m i else 0 := fun i _ => by
    have hdiv : (i.gcd m).divisors = m.divisors.filter (· ∣ i) := by
      ext d; simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨⟨h2, by omega⟩, h1⟩,
        fun ⟨⟨h2, _⟩, h1⟩ => ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_right (by omega)⟩⟩
    rw [← sum_filter, ← hdiv, ← sum_mul, hmu]; split_ifs <;> simp
  rw [sum_filter, sum_congr rfl step1, sum_comm, a, ← sum_neg_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hdpos := Nat.pos_of_mem_divisors hd
  obtain ⟨e, he⟩ := (Nat.mem_divisors.mp hd).1
  obtain ⟨q, rfl⟩ : Odd e := (Nat.odd_mul.mp (he ▸ hodd)).2
  have himg : (Icc 1 m).filter (d ∣ ·) = (Icc 1 (2 * q + 1)).image (d * ·) := by
    ext i; simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩; refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases k with _ | k <;> [simp at h1; omega]
      · exact Nat.le_of_mul_le_mul_left (he ▸ h2) hdpos
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hdpos (by omega), he ▸ Nat.mul_le_mul_left d h2⟩, dvd_mul_right d k⟩
  rw [← sum_filter, ← mul_sum, himg, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hdpos h)]
  have hsc : ∀ k ∈ Icc 1 (2 * q + 1), term m (d * k) = (d : ℤ) * term (2 * q + 1) k := fun k _ => by
    rw [he]; unfold term; rw [← Nat.mul_sub, Nat.mul_min_mul_left]; push_cast; ring
  rw [sum_congr rfl hsc, ← mul_sum, total q]; ring

lemma a_even (s m : ℕ) (hodd : Odd m) : a (2 ^ (s + 1) * m) = -(a m) := by
  let F : ArithmeticFunction ℤ := pmul ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) moebius * (zeta : ArithmeticFunction ℤ)
  have hmult : F.IsMultiplicative :=
    (isMultiplicative_id.natCast.pmul isMultiplicative_moebius).mul isMultiplicative_zeta.natCast
  have hF (n : ℕ) : a n = F n := by
    rw [coe_mul_zeta_apply, a]; exact sum_congr rfl fun d _ => by simp [pmul_apply]
  have h2 : a (2 ^ (s + 1)) = -1 := by
    rw [a, Nat.sum_divisors_prime_pow Nat.prime_two, sum_range_succ', sum_range_succ']
    rw [sum_eq_zero fun x _ => by rw [moebius_apply_prime_pow Nat.prime_two (by omega)]; simp]
    simp [moebius_apply_prime Nat.prime_two]
  rw [hF, hmult.map_mul_of_coprime (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)),
    ← hF, ← hF, h2]; ring

end A023900

open OMA.S_oeis_a023900 in
theorem OMA.solution : type_of% @OMA.S_oeis_a023900.main := by
  intro n t m _ hodd hnm
  have hm := hodd.pos
  have hI := A023900.coprime_sum m hodd
  have hII : ∑ i ∈ (Icc 1 m).filter (fun i => 1 < i.gcd m), term m i = -1 + a m := by
    have hsplit := sum_filter_add_sum_filter_not (Icc 1 m) (fun i => i.gcd m = 1) (term m)
    have hfilt : (Icc 1 m).filter (fun i => ¬ i.gcd m = 1) = (Icc 1 m).filter (fun i => 1 < i.gcd m) :=
      filter_congr fun i _ => by have := Nat.gcd_pos_of_pos_right i hm; omega
    obtain ⟨q, hq⟩ := hodd
    rw [hfilt, hI, show ∑ i ∈ Icc 1 m, term m i = -1 from hq ▸ A023900.total q] at hsplit; linarith
  rcases t with _ | s
  · simp only [pow_zero, one_mul] at hnm; subst hnm
    rw [if_pos rfl, if_neg (lt_irrefl _), hI, hII]; constructor <;> ring
  · have h2 : 2 ≤ 2 ^ (s + 1) := by have := Nat.one_le_two_pow (n := s); rw [pow_succ']; omega
    have hlt : m < n := by rw [hnm]; nlinarith
    rw [if_neg (by omega), if_pos hlt, hI, hII, hnm, A023900.a_even s m hodd]; constructor <;> ring
