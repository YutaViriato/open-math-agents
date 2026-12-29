import OMAReductions.R_mo_432432_R2

-- Reduction mo-432432.R2.H2.R2 of step mo-432432.R2.H2
-- Credit: @YutaViriato

namespace OMA.R_mo_432432_R2_H2_R2

open QuadraticAlgebra

/- Write ω² = -1 - ω. Evaluation at -z is multiplicative modulo z²-z+1.
   A divisor of this modulus is a norm, with a choice of factor above
   that particular root. The descent below avoids a UFD assumption. -/

lemma norm_coordinate (x : QuadraticAlgebra ℤ (-1) (-1)) :
    x.norm = x.re^2 - x.re*x.im + x.im^2 := by
  rw [norm_def]
  ring

lemma norm_seed (z : ℤ) :
    (⟨z,1⟩ : QuadraticAlgebra ℤ (-1) (-1)).norm = z^2-z+1 := by
  rw [norm_coordinate]
  simp

/-- Exact division of z+ω by X when the factor matches the root -z.
    The quotient matches the same root for the complementary modulus. -/
lemma divide_seed (z m n : ℤ) (hm : 0 < m) (hq : z^2-z+1 = m*n)
    (X : QuadraticAlgebra ℤ (-1) (-1)) (hx : X.norm = m)
    (hr : m ∣ X.re-X.im*z) :
    ∃ Y : QuadraticAlgebra ℤ (-1) (-1),
      X*Y = ⟨z,1⟩ ∧ Y.norm = n ∧ n ∣ Y.re-Y.im*z := by
  obtain ⟨d,hd⟩ := hr
  let c := d*z+X.im*n
  have hc : m*c = (X.re-X.im)*z+X.im := by
    unfold c
    linear_combination -z * hd - X.im * hq
  rw [norm_coordinate] at hx
  have product : X * (⟨c,d⟩ : QuadraticAlgebra ℤ (-1) (-1)) = ⟨z,1⟩ := by
    ext
    · change X.re*c + -1*X.im*d = z
      apply mul_left_cancel₀ hm.ne'
      linear_combination X.re * hc + X.im * hd + z * hx
    · change X.re*d + X.im*c + -1*X.im*d = 1
      apply mul_left_cancel₀ hm.ne'
      linear_combination X.im * hc - (X.re-X.im) * hd + hx
  refine ⟨⟨c,d⟩, product, ?_, X.im, ?_⟩
  · have eq := congrArg (QuadraticAlgebra.norm (a := (-1:ℤ)) (b := -1)) product
    rw [map_mul, norm_seed, hq, norm_coordinate X, hx] at eq
    exact mul_left_cancel₀ hm.ne' eq
  · change c-d*z=n*X.im
    unfold c
    ring

lemma norm_root (m z : ℤ) (hm : 0 < m) (h : m ∣ z^2-z+1) :
    ∃ X : QuadraticAlgebra ℤ (-1) (-1), X.norm = m ∧ m ∣ X.re-X.im*z := by
  by_cases one : m = 1
  · exact ⟨1, by simp [one], by simp [one]⟩
  let r := z % m
  have r0 : 0 ≤ r := Int.emod_nonneg _ hm.ne'
  have r1 : r < m := Int.emod_lt_of_pos _ hm
  have congr : m ∣ z-r := ⟨z/m, by unfold r; linarith [Int.emod_add_mul_ediv z m]⟩
  have div : m ∣ r^2-r+1 := by
    rw [show r^2-r+1 = (z^2-z+1)-(z-r)*(z+r-1) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_left congr _)
  obtain ⟨n,hn⟩ := div
  have n0 : 0 < n := by
    by_contra! hle
    nlinarith [sq_nonneg (2*r-1), mul_nonpos_of_nonneg_of_nonpos hm.le hle]
  have lt : n < m := by
    apply lt_of_mul_lt_mul_left _ hm.le
    rw [← hn]
    nlinarith [show r+1 ≤ m by omega, show 2 ≤ m by omega]
  obtain ⟨X,hx,hr⟩ := norm_root n r n0 ⟨m, by rw [hn,mul_comm]⟩
  obtain ⟨Y,_,hy,hd⟩ := divide_seed r n m n0 (by rw [hn,mul_comm]) X hx hr
  refine ⟨Y,hy,?_⟩
  rw [show Y.re-Y.im*z = (Y.re-Y.im*r) - (z-r)*Y.im by ring]
  exact dvd_sub hd (dvd_mul_of_dvd_left congr _)
termination_by m.toNat
decreasing_by omega

lemma factor_mul (z m n : ℤ) (X Y : QuadraticAlgebra ℤ (-1) (-1))
    (h : m*n ∣ z^2-z+1) (hx : m ∣ X.re-X.im*z) (hy : n ∣ Y.re-Y.im*z) :
    m*n ∣ (X*Y).re-(X*Y).im*z := by
  rw [show (X*Y).re-(X*Y).im*z =
      (X.re-X.im*z)*(Y.re-Y.im*z) - (z^2-z+1)*(X.im*Y.im) by
        rw [re_mul, im_mul]; ring]
  exact dvd_sub (mul_dvd_mul hx hy) (dvd_mul_of_dvd_left h _)

lemma factor_pow (z m : ℤ) (X : QuadraticAlgebra ℤ (-1) (-1))
    (hx : m ∣ X.re-X.im*z) (k : ℕ) (h : m^k ∣ z^2-z+1) :
    m^k ∣ (X^k).re-(X^k).im*z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at h
    rw [pow_succ, pow_succ]
    exact factor_mul z _ _ _ _ h (ih (dvd_trans (dvd_mul_right _ _) h)) hx

/-- Factor the seed with a fixed factor D of norm 1 or 3. Since 3-2=1,
    a leftover unit E can be absorbed as (star E)^2 E^3. -/
lemma extract (z u v : ℤ) (hu : 0 < u) (hv : 0 < v)
    (D : QuadraticAlgebra ℤ (-1) (-1)) (hd : D.norm ∣ D.re-D.im*z)
    (hq : z^2-z+1 = D.norm * (u^2*v^3)) :
    ∃ X Y : QuadraticAlgebra ℤ (-1) (-1), X.norm = u ∧ Y.norm = v ∧
      D * (X^2 * Y^3) = ⟨z,1⟩ := by
  have huv : u^2*v^3 ∣ z^2-z+1 := by rw [hq]; exact dvd_mul_left _ _
  have hu2 := dvd_trans (dvd_mul_right _ _) huv
  have hv3 := dvd_trans (dvd_mul_left _ _) huv
  obtain ⟨X,hx,rx⟩ := norm_root u z hu (dvd_trans (dvd_pow_self u (by decide : 2 ≠ 0)) hu2)
  obtain ⟨Y,hy,ry⟩ := norm_root v z hv (dvd_trans (dvd_pow_self v (by decide : 3 ≠ 0)) hv3)
  let A := D * (X^2 * Y^3)
  have ha : A.norm = z^2-z+1 := by
    unfold A
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← hq]
  have ra : z^2-z+1 ∣ A.re-A.im*z := by
    have r := factor_mul z _ _ _ _ huv (factor_pow z u X rx 2 hu2) (factor_pow z v Y ry 3 hv3)
    have h := factor_mul z _ _ D _ (dvd_of_eq hq.symm) hd r
    rw [← hq] at h
    exact h
  have pos : 0 < z^2-z+1 := by nlinarith [sq_nonneg (2*z-1)]
  obtain ⟨E,he,normE,_⟩ := divide_seed z _ 1 pos (mul_one _).symm A ha ra
  have unit : E * star E = 1 := by rw [← algebraMap_norm_eq_mul_star, normE, map_one]
  refine ⟨X * star E, Y * E, by rw [map_mul, QuadraticAlgebra.norm_star, normE, mul_one, hx],
    by rw [map_mul, normE, mul_one, hy], ?_⟩
  calc
    _ = A * E * (E * star E)^2 := by unfold A; ring
    _ = _ := by rw [unit, one_pow, mul_one, he]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/mo-432432.R1.lean#L108-L177 (via LTS Wiki)
lemma powerful_nat_eq_sq_mul_cube (n : ℕ) (hn : 0 < n)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, 1, by omega, by omega, squarefree_one, by ring⟩
    · set p := n.minFac with hp_def
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      have hp2n : p ^ 2 ∣ n := hpow p hp hpn
      set m := n / p ^ 2 with hm_def
      have hnm : n = p ^ 2 * m := (Nat.mul_div_cancel' hp2n).symm
      have hm_pos : 0 < m :=
        Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hnm; omega
      have hm_lt : m < n := by
        have hp2_gt : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        nlinarith
      by_cases hpm : p ∣ m ∧ ¬ p ^ 2 ∣ m
      · set m' := m / p with hm'_def
        have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm.1).symm
        have hnm' : n = p ^ 3 * m' := by rw [hnm, hmm']; ring
        have hm'_pos : 0 < m' :=
          Nat.pos_of_ne_zero fun hm'0 => by rw [hm'0, mul_zero] at hmm'; omega
        have hm'_lt : m' < n := by
          have hp3_gt : 1 < p ^ 3 := by
            have := hp.two_le
            nlinarith
          nlinarith
        have hnotpm' : ¬ p ∣ m' := by
          intro hd
          apply hpm.2
          rcases hd with ⟨t, ht⟩
          exact ⟨t, by rw [hmm', ht]; ring⟩
        have hm'_pow : ∀ q : ℕ, q.Prime → q ∣ m' → q ^ 2 ∣ m' := by
          intro q hq hqm'
          have hqp : q ≠ p := fun h => hnotpm' (h ▸ hqm')
          have hqn : q ∣ n := dvd_trans hqm' ⟨p ^ 3, by rw [hnm']; ring⟩
          have hq2n : q ^ 2 ∣ p ^ 3 * m' := by rw [← hnm']; exact hpow q hq hqn
          have hcop : Nat.Coprime (q ^ 2) (p ^ 3) :=
            ((Nat.coprime_primes hq hp).mpr hqp).pow 2 3
          exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, ha, hb, hbsqf, hm'_eq⟩ := ih m' hm'_lt hm'_pos hm'_pow
        have hnotpb : ¬ p ∣ b := by
          intro hpb
          apply hnotpm'
          rw [hm'_eq]
          exact dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) _
        have hcop_pb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hnotpb
        have hsqf_pb : Squarefree (p * b) :=
          Nat.squarefree_mul_iff.mpr ⟨hcop_pb, hp.squarefree, hbsqf⟩
        refine ⟨a, p * b, ha, Nat.mul_pos hp.pos hb, hsqf_pb, ?_⟩
        rw [hnm', hm'_eq]; ring
      · have hm_pow : ∀ q : ℕ, q.Prime → q ∣ m → q ^ 2 ∣ m := by
          intro q hq hqm
          by_cases hqp : q = p
          · subst hqp
            by_contra hnot
            exact hpm ⟨hqm, hnot⟩
          · have hqn : q ∣ n := dvd_trans hqm ⟨p ^ 2, by rw [hnm]; ring⟩
            have hq2n : q ^ 2 ∣ p ^ 2 * m := by rw [← hnm]; exact hpow q hq hqn
            have hcop : Nat.Coprime (q ^ 2) (p ^ 2) :=
              ((Nat.coprime_primes hq hp).mpr hqp).pow 2 2
            exact hcop.dvd_of_dvd_mul_left hq2n
        obtain ⟨a, b, ha, hb, hbsqf, hm_eq⟩ := ih m hm_lt hm_pos hm_pow
        refine ⟨p * a, b, Nat.mul_pos hp.pos ha, hb, hbsqf, ?_⟩
        rw [hnm, hm_eq]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/mo-432432.R1.lean#L294-L301 (via LTS Wiki)
lemma prime_dvd_mul_int {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp h
  rcases hp.dvd_mul.mp hnat with ha | hb
  · exact Or.inl (Int.natCast_dvd.mpr ha)
  · exact Or.inr (Int.natCast_dvd.mpr hb)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/mo-432432.R1.lean#L303-L322 (via LTS Wiki)
lemma prime_dvd_factor_coprime (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hcop : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ a → (q : ℤ) ∣ b → q ≠ p)
    (hpow : (p : ℤ) ∣ a * b → (p : ℤ) ^ 2 ∣ a * b)
    (hpa : (p : ℤ) ∣ a) : (p : ℤ) ^ 2 ∣ a := by
  have hpab : (p : ℤ) ^ 2 ∣ a * b := hpow (dvd_mul_of_dvd_left hpa b)
  have hnotpb : ¬ (p : ℤ) ∣ b := fun hpb => hcop p hp hpa hpb rfl
  rcases hpa with ⟨c, rfl⟩
  have hpc : (p : ℤ) ∣ c * b := by
    rcases hpab with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    have hne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hne
    calc
      (p : ℤ) * (c * b) = (p : ℤ) * c * b := by ring
      _ = (p : ℤ) ^ 2 * d := hd
      _ = (p : ℤ) * ((p : ℤ) * d) := by ring
  rcases prime_dvd_mul_int hp hpc with hpc' | hpb
  · rcases hpc' with ⟨e, rfl⟩
    exact ⟨e, by ring⟩
  · exact absurd hpb hnotpb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/mo-432432.R1.lean#L324-L330 (via LTS Wiki)
lemma int_abs_pow_of_powerful (m : ℤ)
    (hpow : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → (p : ℤ) ^ 2 ∣ m) :
    ∀ p : ℕ, p.Prime → p ∣ m.natAbs → p ^ 2 ∣ m.natAbs := by
  intro p hp hdvd
  have h1 : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hdvd
  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ m := by simpa using hpow p hp h1
  exact Int.natCast_dvd.mp h2

lemma split_powerful (z M R : ℤ) (hm : 0 < M) (he : z^3+1 = M*R)
    (cop : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → (p:ℤ) ∣ R → False)
    (power : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ z^3+1 → (p:ℤ)^2 ∣ z^3+1) :
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Squarefree v ∧ M = (u:ℤ)^2 * (v:ℤ)^3) ∧
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ R → (p:ℤ)^2 ∣ R) := by
  rw [he] at power
  have pm : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → (p:ℤ)^2 ∣ M := fun p hp =>
    prime_dvd_factor_coprime p hp M R
      (fun q hq h1 h2 => False.elim (cop q hq h1 h2)) (power p hp)
  obtain ⟨u,v,hu,hv,sv,eq⟩ := powerful_nat_eq_sq_mul_cube M.natAbs
    (Int.natAbs_pos.mpr hm.ne') (int_abs_pow_of_powerful M pm)
  have eq' : M = (u:ℤ)^2 * (v:ℤ)^3 := by
    have := congrArg (fun n : ℕ => (n:ℤ)) eq
    simpa [Int.natAbs_of_nonneg hm.le] using this
  refine ⟨⟨u,v,hu,hv,sv,eq'⟩, ?_⟩
  rw [mul_comm M R] at power
  exact fun p hp => prime_dvd_factor_coprime p hp R M
    (fun q hq h1 h2 => False.elim (cop q hq h2 h1)) (power p hp)

lemma three_only {p : ℕ} (hp : p.Prime) (h : (p:ℤ) ∣ 3) : p = 3 :=
  ((Nat.dvd_prime Nat.prime_three).mp
    (show p ∣ 3 from Int.natCast_dvd_natCast.mp (by simpa using h))).resolve_left hp.ne_one

/-- Cubing a unit kills the three rotations. -/
lemma cube_unit (Y : QuadraticAlgebra ℤ (-1) (-1)) (h : Y.norm = 1) :
    Y^3 = 1 ∨ Y^3 = -1 := by
  rw [norm_coordinate] at h
  obtain ⟨a,b⟩ := Y
  change a^2-a*b+b^2=1 at h
  have ha : a^2 ≤ 1 := by nlinarith [sq_nonneg (2*b-a)]
  have hb : b^2 ≤ 1 := by nlinarith [sq_nonneg (2*a-b)]
  have ra : a = -1 ∨ a = 0 ∨ a = 1 := by
    have : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
    omega
  have rb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    omega
  rcases ra with rfl | rfl | rfl <;> rcases rb with rfl | rfl | rfl <;> norm_num at h
  all_goals first | (left; ext <;> norm_num [pow_succ, re_mul, im_mul] <;> done)
                  | (right; ext <;> norm_num [pow_succ, re_mul, im_mul])

/-- The positive sign would force a square to be -1 modulo 3. -/
lemma pell_pair (X Y : QuadraticAlgebra ℤ (-1) (-1)) (hy : Y.norm = 1)
    (h : 2*(X^2*Y^3).im-(X^2*Y^3).re = 1) :
    ∃ b c : ℤ, c^2-3*b^2 = 1 ∧ (X^2*Y^3).im = -(b*(3*b+2*c)) := by
  rcases cube_unit Y hy with e | e
  · rw [e,mul_one,sq,re_mul,im_mul] at h
    let c := X.re-2*X.im
    have hneg : c^2+1 = 3*X.im^2 := by unfold c; linarith
    have rem : c%3 = 0 ∨ c%3 = 1 ∨ c%3 = 2 := by omega
    have div : (3:ℤ) ∣ (c%3)^2 + 1 := by
      rw [show (c%3)^2+1 = (c^2+1)-(c-c%3)*(c+c%3) by ring, hneg]
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (by omega) _)
    rcases rem with r | r | r <;> rw [r] at div <;> norm_num at div
  · rw [e,mul_neg_one,sq,re_neg,im_neg,re_mul,im_mul] at h
    refine ⟨X.im,X.re-2*X.im,by linarith,?_⟩
    rw [e,mul_neg_one,sq,im_neg,im_mul]
    ring

lemma odd_common (b c : ℤ) (h : c^2-3*b^2=1) (p : ℕ) (hp : p.Prime)
    (hb : (p:ℤ) ∣ b) (hd : (p:ℤ) ∣ 3*b+2*c) : p = 2 := by
  have h2 : (p:ℤ) ∣ 2 := by
    rw [show (2:ℤ) = (3*b+2*c)*c-b*(3*c+6*b) by linarith]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hb _)
  exact ((Nat.dvd_prime Nat.prime_two).mp
    (show p ∣ 2 from Int.natCast_dvd_natCast.mp (by simpa using h2))).resolve_left hp.ne_one

/-- No factor 1-ω. Only the linear coordinate needs a valuation-one witness.
    Norm one for Y is excluded by a gap between consecutive squares. -/
def H1 : Prop :=
  ∀ X Y : QuadraticAlgebra ℤ (-1) (-1),
    let W := X^2 * Y^3
    W.im = 1 → W.re < -24 → ¬ (3:ℤ) ∣ W.re+1 →
    1 < Y.norm → Squarefree Y.norm.natAbs →
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ W.re+1 ∧ ¬ (p:ℤ)^2 ∣ W.re+1

/-- After removing 1-ω, the coefficient equation is 2 W.im - W.re = 1.
    For a nonunit Y, test W.im away from 3. -/
def H2 : Prop :=
  ∀ X Y : QuadraticAlgebra ℤ (-1) (-1),
    let W := X^2 * Y^3
    2*W.im-W.re = 1 → W.im ≤ -8 → 1 < Y.norm → Squarefree Y.norm.natAbs →
    ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p:ℤ) ∣ W.im ∧ ¬ (p:ℤ)^2 ∣ W.im

/-- The unit case is a Pell family. Away from 2 and 3 the two factors
    can be tested for a simple prime divisor separately. -/
def H3 : Prop :=
  ∀ b c : ℤ, c^2-3*b^2 = 1 → 8 ≤ b*(3*b+2*c) →
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧
      (((p:ℤ) ∣ b ∧ ¬ (p:ℤ)^2 ∣ b) ∨
       ((p:ℤ) ∣ 3*b+2*c ∧ ¬ (p:ℤ)^2 ∣ 3*b+2*c))

theorem main : H1 → H2 → H3 → OMA.R_mo_432432_R2.H2 := by
  intro plain ramified pell z hz power
  exfalso
  by_cases h3 : (3:ℤ) ∣ z+1
  · obtain ⟨k,hk⟩ := h3
    have zval : z = 3*k-1 := by omega
    let M := 3*k^2-3*k+1
    have hm : 0 < M := by unfold M; nlinarith [sq_nonneg (2*k-1)]
    have cop : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → (p:ℤ) ∣ 9*k → False := by
      intro p hp hM hR
      have hN : (p:ℤ) ∣ 3*k := by
        rcases prime_dvd_mul_int hp hR with h9 | h
        · rw [show (9:ℤ) = 3*3 by norm_num] at h9
          exact dvd_mul_of_dvd_left ((prime_dvd_mul_int hp h9).elim id id) _
        · exact dvd_mul_of_dvd_right h _
      have h1 : (p:ℤ) ∣ 1 := by
        rw [show (1:ℤ) = M - (3*k)*(k-1) by unfold M; ring]
        exact dvd_sub hM (dvd_mul_of_dvd_left hN _)
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h1))
    have fac : z^3+1 = M*(9*k) := by rw [zval]; unfold M; ring
    obtain ⟨⟨u,v,hu,hv,sv,eq⟩,pr⟩ := split_powerful z M (9*k) hm fac cop power
    let D : QuadraticAlgebra ℤ (-1) (-1) := ⟨1,-1⟩
    have nd : D.norm = 3 := by rw [norm_coordinate]; norm_num [D]
    have rd : D.norm ∣ D.re-D.im*z := by
      rw [nd]
      change (3:ℤ) ∣ 1-(-1)*z
      exact ⟨k,by omega⟩
    have hq : z^2-z+1 = D.norm * ((u:ℤ)^2*(v:ℤ)^3) := by
      rw [nd,← eq,zval]; unfold M; ring
    obtain ⟨X,Y,_,ny,hxy⟩ := extract z u v (by positivity) (by positivity) D rd hq
    let W := X^2 * Y^3
    have re : W.re+W.im = z := by
      have h := congrArg QuadraticAlgebra.re hxy
      change 1*W.re+(-1)*(-1)*W.im=z at h
      linarith
    have im : 2*W.im-W.re = 1 := by
      have h := congrArg QuadraticAlgebra.im hxy
      change 1*W.im+(-1)*W.re+(-1)*(-1)*W.im=1 at h
      linarith
    have wk : W.im = k := by omega
    have small : W.im ≤ -8 := by omega
    have witness : ∃ p : ℕ, p.Prime ∧ p ≠ 3 ∧ (p:ℤ) ∣ W.im ∧ ¬ (p:ℤ)^2 ∣ W.im := by
      by_cases big : 1 < Y.norm
      · exact ramified X Y im small big (by simpa [ny])
      have unit : Y.norm = 1 := by omega
      obtain ⟨b,c,hpell,eqk⟩ := pell_pair X Y unit im
      change W.im = -(b*(3*b+2*c)) at eqk
      rw [eqk] at small ⊢
      obtain ⟨p,hp,gt,hit⟩ := pell b c hpell (by omega)
      refine ⟨p,hp,by omega,?_⟩
      simp only [dvd_neg]
      rcases hit with ⟨hb,hb2⟩ | ⟨hd,hd2⟩
      · refine ⟨dvd_mul_of_dvd_left hb _, fun h2 => hb2 ?_⟩
        refine prime_dvd_factor_coprime p hp b (3*b+2*c) ?_ (fun _ => h2) hb
        intro q hq h1 h2' heq
        have := odd_common b c hpell q hq h1 h2'
        omega
      · refine ⟨dvd_mul_of_dvd_right hd _, fun h2 => hd2 ?_⟩
        rw [mul_comm b] at h2
        refine prime_dvd_factor_coprime p hp (3*b+2*c) b ?_ (fun _ => h2) hd
        intro q hq h1 h2' heq
        have := odd_common b c hpell q hq h2' h1
        omega
    obtain ⟨p,hp,ne,hp1,hp2⟩ := witness
    rw [wk] at hp1 hp2
    apply hp2
    refine prime_dvd_factor_coprime p hp k 9 ?_ ?_ hp1
    · intro q hq' _ h9 e
      subst q
      rw [show (9:ℤ) = 3*3 by norm_num] at h9
      exact ne (three_only hp ((prime_dvd_mul_int hp h9).elim id id))
    · rw [mul_comm k 9]
      exact pr p hp
  · let M := z^2-z+1
    have hm : 0 < M := by unfold M; nlinarith [sq_nonneg (2*z-1)]
    have cop : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ M → (p:ℤ) ∣ z+1 → False := by
      intro p hp hM hR
      have h : (p:ℤ) ∣ 3 := by
        rw [show (3:ℤ) = M - (z+1)*(z-2) by unfold M; ring]
        exact dvd_sub hM (dvd_mul_of_dvd_left hR _)
      have := three_only hp h
      subst p
      exact h3 (by simpa using hR)
    have fac : z^3+1 = M*(z+1) := by unfold M; ring
    obtain ⟨⟨u,v,hu,hv,sv,eq⟩,pr⟩ := split_powerful z M (z+1) hm fac cop power
    have big : 1 < (v:ℤ) := by
      by_contra! h
      have e : (v:ℤ) = 1 := by omega
      rw [e,one_pow,mul_one] at eq
      unfold M at eq
      have lo : -z < (u:ℤ) := by nlinarith
      have hi : (u:ℤ) < 1-z := by nlinarith
      omega
    obtain ⟨X,Y,_,ny,hxy⟩ := extract z u v (by positivity) (by positivity) 1
      (by simp) (by rw [QuadraticAlgebra.norm_one,one_mul]; exact eq)
    rw [one_mul] at hxy
    obtain ⟨p,hp,hp1,hp2⟩ := plain X Y (by rw [hxy]) (by rw [hxy]; exact hz)
      (by rw [hxy]; exact h3) (by rwa [ny]) (by simpa [ny])
    rw [hxy] at hp1 hp2
    exact hp2 (pr p hp hp1)

end OMA.R_mo_432432_R2_H2_R2
