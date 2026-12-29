import OMAStatements.S_oeis_a077373

-- Credit: @NONO6202 (PR #208777)
-- Source: https://oeis.org/A077373

open OMA.S_oeis_a077373 Nat

namespace OuterDigits

def check (a b : ℕ) : Bool :=
  (List.range 60).all fun i => fib i % 10 != b ||
    let fi := fib i % 832040
    (List.range 60).all fun k =>
      let c := (a * 10 ^ (5 + k) + b) % 832040
      (List.range 60).all fun j =>
        (fi != (10 * fib j + c) % 832040) ||
        (a == 8 && (i == 11 || i == 49) && j % 30 == 0 && k == 56)

set_option maxHeartbeats 2400000 in
lemma dec_all :
    (check 1 3 && check 2 1 && check 3 4 && check 5 5 && check 8 9) = true ∧
    (let c := (8 * 10 ^ 61 + 9) % 224
     (List.range 240).all (fun i => !(i % 60 == 11 || i % 60 == 49) ||
      let fi := fib i % 224
      (List.range 240).all (fun j => j % 30 != 0 || fi != (10 * fib j + c) % 224))) = true ∧
    (List.range 26).all (fun i => fib i ≤ 89 || (List.range 12).all (fun r =>
      fib r != external (fib i) || (List.range 26).all (fun j => fib j != internal (fib i)))) = true ∧
    fib 60 ≡ 0 [MOD 832040] ∧ fib 61 ≡ 1 [MOD 832040] ∧ 10 ^ 65 ≡ 10 ^ 5 [MOD 832040] ∧
    fib 240 ≡ 0 [MOD 224] ∧ fib 241 ≡ 1 [MOD 224] ∧ 10 ^ 65 ≡ 10 ^ 5 [MOD 224] := by
  decide +kernel

lemma period (f : ℕ → ℕ) {M t : ℕ} (h : ∀ r, f (r + t) ≡ f r [MOD M]) (i : ℕ) :
    f (i % t) ≡ f i [MOD M] := by
  have aux (r q : ℕ) : f r ≡ f (r + t * q) [MOD M] := by
    induction q with
    | zero => simp; rfl
    | succ q ih => rw [Nat.mul_succ, ← add_assoc]; exact ih.trans (h _).symm
  simpa only [Nat.mod_add_div] using aux (i % t) (i / t)

lemma fibPeriod {M t : ℕ} (z : fib t ≡ 0 [MOD M]) (o : fib (t + 1) ≡ 1 [MOD M]) (i : ℕ) :
    fib (i % t) ≡ fib i [MOD M] :=
  period fib (fun r => by
    induction r using Nat.twoStepInduction with
    | zero => simpa using z
    | one => simpa [add_comm] using o
    | more n h0 h1 =>
      rw [show n + 2 + t = n + t + 2 by omega, fib_add_two, fib_add_two (n := n)]
      rw [show n + 1 + t = n + t + 1 by omega] at h1
      exact h0.add h1) i

lemma powPeriod {M : ℕ} (z : 10 ^ 65 ≡ 10 ^ 5 [MOD M]) (u : ℕ) :
    10 ^ (5 + u % 60) ≡ 10 ^ (5 + u) [MOD M] :=
  period (fun n => 10 ^ (5 + n)) (fun r => by
    rw [show 5 + (r + 60) = 65 + r by omega, pow_add, pow_add 10 5 r]
    exact z.mul_right _) u

lemma bound {i r j : ℕ} (ex : fib r = external (fib i)) (inn : fib j = internal (fib i)) :
    fib i ≤ 89 := by
  by_contra! large
  let m := (digits 10 (fib i)).length - 1
  have hi := Nat.lt_base_pow_length_digits (m := fib i) (b := 10) (by decide)
  have lo := Nat.base_pow_length_digits_le 10 (fib i) (by decide) (by omega)
  have len : (digits 10 (fib i)).length = m + 1 := by
    have : (digits 10 (fib i)).length ≠ 0 := fun z => by rw [z, pow_zero] at hi; omega
    dsimp [m]; omega
  rw [len, pow_succ] at hi lo
  let a := fib i / 10 ^ m
  let b := fib i % 10
  have ha : 0 < a := (Nat.le_div_iff_mul_le (by positivity : 0 < 10 ^ m)).mpr (by omega)
  have hb : b < 10 := Nat.mod_lt _ (by decide)
  have hr : r < 12 := by
    by_contra! bad; have := fib_mono bad; have : fib 12 = 144 := by decide +kernel
    have : a < 10 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ m)).mpr (by omega)
    rw [external, if_neg (by omega)] at ex; change fib r = 10 * a + b at ex; omega
  by_cases short : m < 5
  · have h5 : fib i < 100000 := hi.trans_le
      (by have := Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ 4 by omega); omega)
    have cut (k : ℕ) (hk : fib k < 100000) : k < 26 := by
      by_contra! bad; have := fib_mono bad; have : fib 26 = 121393 := (by decide +kernel); omega
    have hj : fib j < 100000 := by
      rw [inn, internal]; exact lt_of_le_of_lt ((Nat.div_le_self ..).trans (Nat.mod_le ..)) h5
    have z := List.all_eq_true.mp dec_all.2.2.1 i (List.mem_range.mpr (cut i h5))
    simp only [decide_eq_false large.not_ge, Bool.false_or] at z
    have w := List.all_eq_true.mp z r (List.mem_range.mpr hr)
    simp only [ex, bne_self_eq_false, Bool.false_or] at w
    have t := List.all_eq_true.mp w j (List.mem_range.mpr (cut j hj))
    simp [inn] at t
  have digitEq : fib r = 10 * a + b := by simpa [external, if_neg (show ¬ fib i < 10 by omega)] using ex
  have ⟨ok, only⟩ : check a b = true ∧ (a = 8 → b = 9) := by
    have hh := dec_all.1; simp only [Bool.and_eq_true] at hh
    have hc : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 5 ∧ b = 5) ∨ (a = 8 ∧ b = 9) := by
      interval_cases r <;> norm_num [fib_add_two] at digitEq <;> omega
    rcases hc with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;> rw [ha', hb']
    · exact ⟨hh.1.1.1.1, by decide⟩
    · exact ⟨hh.1.1.1.2, by decide⟩
    · exact ⟨hh.1.1.2, by decide⟩
    · exact ⟨hh.1.2, by decide⟩
    · exact ⟨hh.2, by decide⟩
  have eq : fib i = 10 * fib j + a * 10 ^ (5 + (m - 5)) + b := by
    rw [show 5 + (m - 5) = m by omega, inn, internal]
    change fib i = 10 * (fib i % 10 ^ m / 10) + (fib i / 10 ^ m) * 10 ^ m + fib i % 10
    have e := Nat.mod_add_div (fib i % 10 ^ m) 10
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : m ≠ 0))] at e
    have e' := Nat.mod_add_div (fib i) (10 ^ m); rw [mul_comm (10 ^ m)] at e'; omega
  have f := fibPeriod dec_all.2.2.2.1 dec_all.2.2.2.2.1
  have g := powPeriod dec_all.2.2.2.2.2.1 (m - 5)
  have h1 : fib (i % 60) % 832040 = (10 * fib (j % 60) + (a * 10 ^ (5 + (m - 5) % 60) + b) % 832040) % 832040 := by
    rw [Nat.add_mod_mod, ← add_assoc]
    exact (f i).trans (eq ▸ (((f j).symm.mul_left 10).add (g.symm.mul_left a)).add_right b)
  have dig : fib (i % 60) % 10 = b := (f i).of_dvd (by decide : 10 ∣ 832040)
  have w := List.all_eq_true.mp ok (i % 60) (List.mem_range.mpr (mod_lt _ (by decide)))
  simp only [dig, bne_self_eq_false, Bool.false_or] at w
  have w := List.all_eq_true.mp (List.all_eq_true.mp w ((m - 5) % 60) (List.mem_range.mpr (mod_lt _ (by decide))))
    (j % 60) (List.mem_range.mpr (mod_lt _ (by decide)))
  simp [h1] at w
  obtain ⟨⟨⟨a8, ii⟩, jj⟩, kk⟩ := w
  have b9 := only a8; rw [a8, b9] at eq
  have f' := fibPeriod dec_all.2.2.2.2.2.2.1 dec_all.2.2.2.2.2.2.2.1
  have g' := powPeriod dec_all.2.2.2.2.2.2.2.2 (m - 5); rw [kk] at g'
  have h2 : fib (i % 240) % 224 = (10 * fib (j % 240) + (8 * 10 ^ 61 + 9) % 224) % 224 := by
    rw [Nat.add_mod_mod, ← add_assoc]
    exact (f' i).trans (eq ▸ (((f' j).symm.mul_left 10).add (g'.symm.mul_left 8)).add_right 9)
  have z := List.all_eq_true.mp dec_all.2.1 (i % 240) (List.mem_range.mpr (mod_lt _ (by decide)))
  have ii' : i % 240 % 60 = 11 ∨ i % 240 % 60 = 49 := by rwa [mod_mod_of_dvd _ (by decide : 60 ∣ 240)]
  have jj' : j % 240 % 30 = 0 := by rw [mod_mod_of_dvd _ (by decide : 30 ∣ 240)]; exact jj
  have good : (i % 240 % 60 == 11 || i % 240 % 60 == 49) = true := by simpa using ii'
  simp only [good, Bool.not_true, Bool.false_or] at z
  have z := List.all_eq_true.mp z (j % 240) (List.mem_range.mpr (mod_lt _ (by decide)))
  simp [jj', h2] at z

end OuterDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a077373.main := by
  refine (Set.finite_Iic 89).subset ?_
  rintro n ⟨⟨i, rfl⟩, ⟨r, hr⟩, ⟨j, hj⟩⟩
  exact OuterDigits.bound hr hj
