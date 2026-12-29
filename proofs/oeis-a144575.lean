import OMAStatements.S_oeis_a144575
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A144575: Mathar's recurrence for the EGF exp(1 - sqrt(1 - 2x - 3x^2))
-/

open scoped ContDiff

namespace OMA.A144575Proof

open OMA.S_oeis_a144575

noncomputable def f (x : ℝ) : ℝ := Real.exp (1 - Real.sqrt (1 - 2 * x - 3 * x ^ 2))
noncomputable def D (k : ℕ) : ℝ → ℝ := iteratedDeriv k f
def U : Set ℝ := {x | 0 < 1 - 2 * x - 3 * x ^ 2} ∩ {x | 0 < 1 + 3 * x}

lemma U_open : IsOpen U :=
  (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))

lemma D_cd (k : ℕ) : ContDiffOn ℝ ∞ (D k) U := by
  induction k with
  | zero =>
    intro x hx
    exact (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.sub
      ((Real.contDiffAt_sqrt hx.1.ne').comp x (by fun_prop)))).contDiffWithinAt
  | succ k ih => simpa [D, iteratedDeriv_succ] using ih.deriv_of_isOpen U_open (m := ∞) (by simp)

lemma D_hd (k : ℕ) {x : ℝ} (hx : x ∈ U) : HasDerivAt (D k) (D (k + 1) x) x := by
  simpa [D, iteratedDeriv_succ] using
    (((D_cd k).contDiffAt (U_open.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

lemma hq (x : ℝ) : HasDerivAt (fun y : ℝ => 1 - 2 * y - 3 * y ^ 2) (-2 - 6 * x) x :=
  ((((hasDerivAt_id' x).const_mul 2).const_sub 1).sub ((hasDerivAt_pow 2 x).const_mul 3)).congr_deriv (by norm_num; ring)

lemma hw (x : ℝ) : HasDerivAt (fun y : ℝ => 1 + 3 * y) 3 x :=
  (((hasDerivAt_id' x).const_mul 3).const_add 1).congr_deriv (by ring)

lemma hs {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y : ℝ => Real.sqrt (1 - 2 * y - 3 * y ^ 2))
      ((-2 - 6 * x) / (2 * Real.sqrt (1 - 2 * x - 3 * x ^ 2))) x :=
  (hq x).sqrt hx.1.ne'

noncomputable def G1 (y : ℝ) : ℝ := f y * ((1 + 3 * y) / Real.sqrt (1 - 2 * y - 3 * y ^ 2))

lemma f_hd {x : ℝ} (hx : x ∈ U) : HasDerivAt f (G1 x) x := by
  refine (((hs hx).const_sub 1).exp).congr_deriv ?_
  have h0 : 0 < Real.sqrt (1 - 2 * x - 3 * x ^ 2) := Real.sqrt_pos.mpr hx.1
  unfold G1 f; field_simp; ring

lemma deriv_zero {g g' : ℝ → ℝ} (hg : ∀ x ∈ U, g x = 0)
    (hd : ∀ x ∈ U, HasDerivAt g (g' x) x) : ∀ x ∈ U, g' x = 0 := fun x hx => by
  have hev : g =ᶠ[nhds x] fun _ => 0 := by filter_upwards [U_open.mem_nhds hx] with y hy; exact hg y hy
  simpa [hev.deriv_eq] using (hd x hx).deriv.symm

lemma E_zero : ∀ x ∈ U,
    (1 - 2 * x - 3 * x ^ 2) * (1 + 3 * x) * D 2 x - 4 * D 1 x - (1 + 3 * x) ^ 3 * D 0 x = 0 := by
  intro x hx
  have h1 : ∀ y ∈ U, D 1 y = G1 y := fun y hy => by simpa [D] using (f_hd hy).deriv
  have hev : D 1 =ᶠ[nhds x] G1 := by filter_upwards [U_open.mem_nhds hx] with y hy; exact h1 y hy
  have h0 : Real.sqrt (1 - 2 * x - 3 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have h2 := ((f_hd hx).mul ((hw x).div (hs hx) h0)).deriv
  change deriv G1 x = _ at h2
  simp only [Pi.div_apply] at h2
  rw [show D 2 x = deriv (D 1) x by simp [D, iteratedDeriv_succ], hev.deriv_eq, h2, h1 x hx, show D 0 x = f x by rfl]
  unfold G1
  set s := Real.sqrt (1 - 2 * x - 3 * x ^ 2)
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hs2 : s ^ 2 = 1 - 2 * x - 3 * x ^ 2 := Real.sq_sqrt hx.1.le
  rw [← hs2]; field_simp; linear_combination (18 * x * f x + 6 * f x) * hs2

lemma E1_zero : ∀ x ∈ U,
    (1 - 2 * x - 3 * x ^ 2) * (1 + 3 * x) * D 3 x + (-3 - 18 * x - 27 * x ^ 2) * D 2 x -
      (1 + 3 * x) ^ 3 * D 1 x - 9 * (1 + 3 * x) ^ 2 * D 0 x = 0 :=
  deriv_zero E_zero fun x hx => by
    have h := ((((hq x).mul (hw x)).mul (D_hd 2 hx)).sub ((D_hd 1 hx).const_mul 4)).sub
      (((hw x).pow 3).mul (D_hd 0 hx))
    exact h.congr_deriv (by norm_num; ring)

lemma E2_zero : ∀ x ∈ U,
    (1 - 2 * x - 3 * x ^ 2) * (1 + 3 * x) * D 4 x + (-2 - 36 * x - 54 * x ^ 2) * D 3 x +
      (-18 - 54 * x - (1 + 3 * x) ^ 3) * D 2 x - 18 * (1 + 3 * x) ^ 2 * D 1 x -
      54 * (1 + 3 * x) * D 0 x = 0 :=
  deriv_zero E1_zero fun x hx => by
    have hp : HasDerivAt (fun y : ℝ => -3 - 18 * y - 27 * y ^ 2) (-18 - 54 * x) x :=
      ((((hasDerivAt_id' x).const_mul 18).const_sub (-3)).sub ((hasDerivAt_pow 2 x).const_mul 27)).congr_deriv (by norm_num; ring)
    have h := ((((((hq x).mul (hw x)).mul (D_hd 3 hx)).add (hp.mul (D_hd 2 hx))).sub
      (((hw x).pow 3).mul (D_hd 1 hx)))).sub ((((hw x).pow 2).const_mul 9).mul (D_hd 0 hx))
    exact h.congr_deriv (by norm_num; ring)

lemma L_zero {x : ℝ} (hx : x ∈ U) :
    (1 - 2 * x - 3 * x ^ 2) * D 4 x - (5 + 15 * x) * D 3 x - (10 + 6 * x + 9 * x ^ 2) * D 2 x -
      (15 + 45 * x) * D 1 x - 27 * D 0 x = 0 := by
  have h1 := E1_zero x hx
  have h2 := E2_zero x hx
  have h : (1 + 3 * x) ^ 2 * ((1 - 2 * x - 3 * x ^ 2) * D 4 x - (5 + 15 * x) * D 3 x -
      (10 + 6 * x + 9 * x ^ 2) * D 2 x - (15 + 45 * x) * D 1 x - 27 * D 0 x) = 0 := by
    linear_combination (1 + 3 * x) * h2 - 3 * h1
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx.2.ne')

lemma itD (n k : ℕ) : iteratedDeriv n (D k) = D (n + k) := by
  simp only [D, iteratedDeriv_eq_iterate, Function.iterate_add_apply]

lemma cdD (n k : ℕ) : ContDiffAt ℝ n (D k) 0 :=
  ((D_cd k).contDiffAt (U_open.mem_nhds ⟨by norm_num, by norm_num⟩)).of_le (by exact_mod_cast le_top)

lemma monomial (n k e : ℕ) (_hk : e ≤ k) :
    iteratedDeriv n (fun y => y ^ e * D k y) 0 = (n.descFactorial e : ℝ) * D (n + k - e) 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (cdD n k)]
  simp only [iteratedDeriv_fun_pow_zero, itD]
  by_cases h : e ≤ n
  · simp [h, Nat.descFactorial_eq_factorial_mul_choose, mul_comm (e.factorial : ℝ),
      show n - e + k = n + k - e by omega]
  · simp [h, Nat.descFactorial_eq_zero_iff_lt.2 (by omega : n < e)]

end OMA.A144575Proof

open OMA.S_oeis_a144575 OMA.A144575Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a144575.main := by
  intro n
  set L : ℝ → ℝ := fun y => D 4 y + (-2) * (y * D 4 y) + (-3) * (y ^ 2 * D 4 y) + (-5) * D 3 y +
    (-15) * (y * D 3 y) + (-10) * D 2 y + (-6) * (y * D 2 y) + (-9) * (y ^ 2 * D 2 y) +
    (-15) * D 1 y + (-45) * (y * D 1 y) + (-27) * D 0 y with hL
  have hev : L =ᶠ[nhds 0] fun _ => 0 := by
    filter_upwards [U_open.mem_nhds ⟨by norm_num, by norm_num⟩] with y hy
    simp only [hL]; linear_combination L_zero hy
  have h := hev.iteratedDeriv_eq n
  have hD := cdD n
  rw [hL] at h
  simp (disch := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_const_mul_field] at h
  have m1 k hk := monomial n k 1 hk
  simp only [pow_one, Nat.descFactorial_one] at m1
  simp (disch := decide) only [m1, monomial, Nat.cast_descFactorial_two, itD,
    iteratedDeriv_fun_const_zero] at h
  change D (n + 4) 0 - _ * D (n + 3) 0 - _ * D (n + 2) 0 - _ * D (n + 1) 0 - _ * D n 0 = 0
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero] at h
  linear_combination h
