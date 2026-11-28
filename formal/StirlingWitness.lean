import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The negative fifth coefficient and all of Theorem 1 for every order `r = q + 3` (`q : ℕ`).
`subsets` uses the lifted recurrence of Deb--Sokal, not a sign assumption. -/

namespace StirlingWitness

def subsets (q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * subsets q n (k + 1) +
      (n + (q + 2) * (k + 1)).choose (q + 2) * subsets q n k

private theorem above (q n k : ℕ) (hk : n < k) : subsets q n k = 0 := by
  induction n generalizing k with
  | zero => simp [subsets, Nat.ne_of_gt hk]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp [subsets, ih k (by omega), ih (k + 1) (by omega)]

@[simp] private theorem s_one (q n : ℕ) : subsets q (n + 1) 1 = 1 := by
  induction n with
  | zero => simp [subsets]
  | succ n ih =>
    change 1 * subsets q (n + 1) 1 + _ * subsets q (n + 1) 0 = 1
    rw [ih]
    simp [subsets]

noncomputable def row (q n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (subsets q n k : ℤ)

@[simp] private theorem row_coeff (q n k : ℕ) :
    (row q n).coeff k = (subsets q n k : ℤ) := by
  classical
  by_cases hk : k < n + 1
  · simp [row, Finsupp.single_apply, hk]
  · simp [row, Finsupp.single_apply, hk, above q n k (by omega)]

private def a (q n : ℕ) : ℤ := subsets q (n + 1) 2
private def N (q n : ℕ) := n + 1 + (q + 2) * 2
private def bin (t k : ℕ) : ℤ := t.choose k
private def h (q n : ℕ) := a q (n + 2) - 2 * a q (n + 1) + a q n

private theorem N_succ (q n : ℕ) : N q (n + 1) = N q n + 1 := by unfold N; omega

private theorem bin_succ (t k : ℕ) : bin (t + 1) (k + 1) = bin t k + bin t (k + 1) := by
  unfold bin
  exact_mod_cast Nat.choose_succ_succ t k

private theorem bin_second (t k : ℕ) :
    bin (t + 2) (k + 2) - 2 * bin (t + 1) (k + 2) + bin t (k + 2) = bin t k := by
  rw [bin_succ (t + 1) (k + 1), bin_succ t k, bin_succ t (k + 1)]
  ring

private theorem a_step (q n : ℕ) : a q (n + 1) = 2 * a q n + bin (N q n) (q + 2) := by
  change ((2 * subsets q (n + 1) 2 + (N q n).choose (q + 2) * subsets q (n + 1) 1 : ℕ) : ℤ) = _
  simp [a, bin]

private theorem h_alt (q n : ℕ) : h q n = a q n + bin (N q n + 1) (q + 2) := by
  unfold h
  rw [a_step q (n + 1), N_succ]
  ring

private theorem h_step (q n : ℕ) : h q (n + 1) = 2 * h q n + bin (N q n) q := by
  rw [h_alt q (n + 1), h_alt q n, a_step, N_succ]
  linarith only [bin_second (N q n) q]

private theorem bin_bound (t k : ℕ) (ht : 2 * k + 1 ≤ t) :
    bin (t + 1) k ≤ 2 * bin t k := by
  cases k with
  | zero => simp [bin]
  | succ k =>
    have hb : bin t k ≤ bin t (k + 1) := by
      unfold bin
      exact_mod_cast Nat.choose_le_succ_of_lt_half_left (r := k) (n := t) (by omega)
    rw [bin_succ]
    linarith

private theorem turan (q n : ℕ) : h q n * h q (n + 2) - h q (n + 1)^2 < 0 := by
  have hn : 0 ≤ h q n := by rw [h_alt]; unfold a bin; positivity
  have hg : 0 < bin (N q n) q := by
    unfold bin
    exact_mod_cast Nat.choose_pos (n := N q n) (k := q) (by unfold N; omega)
  have hb := bin_bound (N q n) q (by unfold N; omega)
  have he : h q n * h q (n + 2) - h q (n + 1)^2 =
      h q n * (bin (N q n + 1) q - 2 * bin (N q n) q) - (bin (N q n) q)^2 := by
    rw [h_step q (n + 1), h_step q n, N_succ]
    ring
  rw [he]
  exact sub_neg_of_lt (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos hn (by linarith)) (sq_pos_of_pos hg))

private theorem convolution (f g : Polynomial ℤ) (t : ℕ) :
    (f * g).coeff t = ∑ i ∈ Finset.range (t + 1), f.coeff i * g.coeff (t - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) t

private theorem cubic (q a b c : ℕ) :
    (row q (a + 1) * row q (b + 1) * row q (c + 1)).coeff 5 =
      (subsets q (a + 1) 3 : ℤ) + subsets q (b + 1) 3 + subsets q (c + 1) 3 +
      (subsets q (a + 1) 2 : ℤ) * subsets q (b + 1) 2 +
      (subsets q (a + 1) 2 : ℤ) * subsets q (c + 1) 2 +
      (subsets q (b + 1) 2 : ℤ) * subsets q (c + 1) 2 := by
  have sz (j : ℕ) : subsets q (j + 1) 0 = 0 := rfl
  norm_num [convolution, Finset.sum_range_succ, sz, row_coeff, s_one]
  ring

noncomputable def window (q n : ℕ) : Matrix (Fin 3) (Fin 3) (Polynomial ℤ) :=
  fun i j => row q (n + (i.val + j.val) + 1)

private theorem window_coeff_five (q n : ℕ) :
    ((window q n).det).coeff 5 = h q n * h q (n + 2) - h q (n + 1)^2 := by
  let p := fun j => row q (n + j + 1)
  have expand : (window q n).det =
      p 0 * p 2 * p 4 + p 1 * p 2 * p 3 + p 1 * p 2 * p 3 -
      p 0 * p 3 * p 3 - p 4 * p 1 * p 1 - p 2 * p 2 * p 2 := by
    rw [Matrix.det_fin_three]
    dsimp [window, p]
    ring
  rw [expand]
  simp only [p, Polynomial.coeff_sub, Polynomial.coeff_add, cubic, h, a]
  ring

theorem negative_fifth_coefficient (q n : ℕ) : ((window q n).det).coeff 5 < 0 := by
  rw [window_coeff_five]
  exact turan q n

private def a1 (q m : ℕ) : ℤ := subsets q m 2
private def h1 (q m : ℕ) : ℤ := a1 q (m + 2) - 2 * a1 q (m + 1) + a1 q m

private theorem h1_succ (q n : ℕ) : h1 q (n + 1) = h q n := rfl

private theorem h_pos (q n : ℕ) : 0 < h q n := by
  rw [h_alt]
  have ha : 0 ≤ a q n := Int.natCast_nonneg _
  have hb : 0 < bin (N q n + 1) (q + 2) := by
    unfold bin
    exact_mod_cast Nat.choose_pos (n := N q n + 1) (k := q + 2) (by unfold N; omega)
  linarith

private theorem h_log_concave_step (q t d : ℕ) (hd : 1 ≤ d) :
    h q t * h q (t + 1 + d) < h q (t + 1) * h q (t + d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have ht := turan q t
    linarith
  | succ d hd ih =>
    have ht := turan q (t + d)
    have hchain : (h q t * h q (t + 1 + (d + 1))) * h q (t + 1 + d) <
        (h q (t + 1) * h q (t + (d + 1))) * h q (t + 1 + d) := by
      calc (h q t * h q (t + 1 + (d + 1))) * h q (t + 1 + d)
          = (h q t * h q (t + 1 + d)) * h q (t + d + 2) := by
              rw [show t + 1 + (d + 1) = t + d + 2 by omega]; ring
        _ < (h q (t + 1) * h q (t + d)) * h q (t + d + 2) :=
              mul_lt_mul_of_pos_right ih (h_pos q (t + d + 2))
        _ = h q (t + 1) * (h q (t + d) * h q (t + d + 2)) := by ring
        _ < h q (t + 1) * (h q (t + d + 1)) ^ 2 :=
              mul_lt_mul_of_pos_left (sub_neg.mp ht) (h_pos q (t + 1))
        _ = (h q (t + 1) * h q (t + (d + 1))) * h q (t + 1 + d) := by
              rw [show t + (d + 1) = t + d + 1 by omega, show t + 1 + d = t + d + 1 by omega]; ring
    exact lt_of_mul_lt_mul_right hchain (h_pos q (t + 1 + d)).le

private theorem h_log_concave_general (q t s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    h q t * h q (t + s + d) < h q (t + s) * h q (t + d) := by
  induction s, hs using Nat.le_induction with
  | base => exact h_log_concave_step q t d hd
  | succ s hs ih =>
    have hs1 := h_log_concave_step q (t + s) d hd
    have hchain : (h q t * h q (t + (s + 1) + d)) * h q (t + s + d) <
        (h q (t + (s + 1)) * h q (t + d)) * h q (t + s + d) := by
      calc (h q t * h q (t + (s + 1) + d)) * h q (t + s + d)
          = (h q t * h q (t + s + d)) * h q (t + (s + 1) + d) := by ring
        _ < (h q (t + s) * h q (t + d)) * h q (t + (s + 1) + d) :=
              mul_lt_mul_of_pos_right ih (h_pos q (t + (s + 1) + d))
        _ = (h q (t + s) * h q (t + s + 1 + d)) * h q (t + d) := by
              rw [show t + s + 1 + d = t + (s + 1) + d by omega]; ring
        _ < (h q (t + s + 1) * h q (t + s + d)) * h q (t + d) :=
              mul_lt_mul_of_pos_right hs1 (h_pos q (t + d))
        _ = (h q (t + (s + 1)) * h q (t + d)) * h q (t + s + d) := by
              rw [show t + (s + 1) = t + s + 1 by omega]; ring
    exact lt_of_mul_lt_mul_right hchain (h_pos q (t + s + d)).le

private theorem h1_minor_neg (q : ℕ) {u₀ u₁ v₀ v₁ : ℕ}
    (huv : 1 ≤ u₀ + v₀) (hu : u₀ < u₁) (hv : v₀ < v₁) :
    h1 q (u₀ + v₀) * h1 q (u₁ + v₁) - h1 q (u₀ + v₁) * h1 q (u₁ + v₀) < 0 := by
  let t := u₀ + v₀ - 1
  let s := u₁ - u₀
  let d := v₁ - v₀
  have h1a : u₀ + v₀ = t + 1 := by omega
  have h1b : u₁ + v₁ = (t + s + d) + 1 := by omega
  have h1c : u₀ + v₁ = (t + d) + 1 := by omega
  have h1d : u₁ + v₀ = (t + s) + 1 := by omega
  rw [h1a, h1b, h1c, h1d, h1_succ, h1_succ, h1_succ, h1_succ,
    mul_comm (h q (t + d)) (h q (t + s))]
  exact sub_neg.mpr (h_log_concave_general q t s d (by omega) (by omega))

private theorem sum_Ico_diff (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ u ∈ Finset.Ico a b, (f (u + 1) - f u) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private theorem mixed_diff_eq_sum_h1 (q : ℕ) {i₀ i₁ j₀ j₁ : ℕ}
    (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁) :
    a1 q (i₁ + j₁) - a1 q (i₁ + j₀) - a1 q (i₀ + j₁) + a1 q (i₀ + j₀) =
      ∑ u ∈ Finset.Ico i₀ i₁, ∑ v ∈ Finset.Ico j₀ j₁, h1 q (u + v) := by
  have hinner : ∀ u : ℕ, ∑ v ∈ Finset.Ico j₀ j₁, h1 q (u + v) =
      (a1 q (u + 1 + j₁) - a1 q (u + 1 + j₀)) - (a1 q (u + j₁) - a1 q (u + j₀)) := fun u => by
    have hstep : ∀ v : ℕ, h1 q (u + v) =
        (a1 q (u + 1 + (v + 1)) - a1 q (u + (v + 1))) -
          (a1 q (u + 1 + v) - a1 q (u + v)) := fun v => by
      unfold h1
      have e1 : u + 1 + (v + 1) = u + v + 2 := by omega
      have e2 : u + (v + 1) = u + v + 1 := by omega
      have e3 : u + 1 + v = u + v + 1 := by omega
      rw [e1, e2, e3]
      ring
    simp_rw [hstep]
    rw [sum_Ico_diff (fun v => a1 q (u + 1 + v) - a1 q (u + v)) hj]
    ring
  simp_rw [hinner]
  rw [sum_Ico_diff (fun u => a1 q (u + j₁) - a1 q (u + j₀)) hi]
  ring

private theorem row_zero (q : ℕ) : row q 0 = 1 := by
  unfold row
  simp [subsets]

private theorem row_coeff_zero_of_pos (q m : ℕ) (hm : 1 ≤ m) : (row q m).coeff 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [row_coeff, subsets]

private theorem row_coeff_one_of_pos (q m : ℕ) (hm : 1 ≤ m) : (row q m).coeff 1 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp [row_coeff]

private theorem row_coeff_two (q m : ℕ) : (row q m).coeff 2 = a1 q m := by
  simp [row_coeff, a1]

private theorem prod2_coeff_zero (f g : Polynomial ℤ) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    (f * g).coeff 0 = 0 := by
  simp [hf, hg]

private theorem prod2_coeff_one (f g : Polynomial ℤ) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    (f * g).coeff 1 = 0 := by
  norm_num [convolution, Finset.sum_range_succ, hf, hg]

private theorem prod2_coeff_two (f g : Polynomial ℤ) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    (f * g).coeff 2 = f.coeff 1 * g.coeff 1 := by
  norm_num [convolution, Finset.sum_range_succ, hf, hg]

private theorem prod2_coeff_three (f g : Polynomial ℤ) (hf : f.coeff 0 = 0) (hg : g.coeff 0 = 0) :
    (f * g).coeff 3 = f.coeff 1 * g.coeff 2 + f.coeff 2 * g.coeff 1 := by
  norm_num [convolution, Finset.sum_range_succ, hf, hg]

private theorem prod3_coeff_lt_three (f₁ f₂ f₃ : Polynomial ℤ)
    (h1 : f₁.coeff 0 = 0) (h2 : f₂.coeff 0 = 0) (h3 : f₃.coeff 0 = 0)
    {d : ℕ} (hd : d < 3) : (f₁ * f₂ * f₃).coeff d = 0 := by
  have hp0 : (f₁ * f₂).coeff 0 = 0 := prod2_coeff_zero f₁ f₂ h1 h2
  have hp1 : (f₁ * f₂).coeff 1 = 0 := prod2_coeff_one f₁ f₂ h1 h2
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl <;>
    · rw [convolution]
      simp [Finset.sum_range_succ, hp0, hp1, h3]

private theorem prod3_coeff_three (f₁ f₂ f₃ : Polynomial ℤ)
    (h1 : f₁.coeff 0 = 0) (h2 : f₂.coeff 0 = 0) (h3 : f₃.coeff 0 = 0) :
    (f₁ * f₂ * f₃).coeff 3 = f₁.coeff 1 * f₂.coeff 1 * f₃.coeff 1 := by
  norm_num [convolution, Finset.sum_range_succ, h1, h2, h3]

private theorem prod3_coeff_four (f₁ f₂ f₃ : Polynomial ℤ)
    (h10 : f₁.coeff 0 = 0) (h20 : f₂.coeff 0 = 0) (h30 : f₃.coeff 0 = 0)
    (h11 : f₁.coeff 1 = 1) (h21 : f₂.coeff 1 = 1) (h31 : f₃.coeff 1 = 1) :
    (f₁ * f₂ * f₃).coeff 4 = f₁.coeff 2 + f₂.coeff 2 + f₃.coeff 2 := by
  norm_num [convolution, Finset.sum_range_succ, h10, h20, h30, h11, h21, h31]
  ring

private theorem prod3_coeff_five (f₁ f₂ f₃ : Polynomial ℤ)
    (h10 : f₁.coeff 0 = 0) (h20 : f₂.coeff 0 = 0) (h30 : f₃.coeff 0 = 0)
    (h11 : f₁.coeff 1 = 1) (h21 : f₂.coeff 1 = 1) (h31 : f₃.coeff 1 = 1) :
    (f₁ * f₂ * f₃).coeff 5 =
      f₁.coeff 3 + f₂.coeff 3 + f₃.coeff 3 +
      f₁.coeff 2 * f₂.coeff 2 + f₁.coeff 2 * f₃.coeff 2 + f₂.coeff 2 * f₃.coeff 2 := by
  norm_num [convolution, Finset.sum_range_succ, h10, h20, h30, h11, h21, h31]
  ring

private theorem mul_coeff_le_three_eq_zero (f g : Polynomial ℤ)
    (hf0 : f.coeff 0 = 0) (hg0 : g.coeff 0 = 0) (hg1 : g.coeff 1 = 0) (hg2 : g.coeff 2 = 0)
    {d : ℕ} (hd : d ≤ 3) : (f * g).coeff d = 0 := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
    norm_num [convolution, Finset.sum_range_succ, hf0, hg0, hg1, hg2]

noncomputable def hankelMinor {k : ℕ} (q : ℕ) (I J : Fin k → ℕ) : Polynomial ℤ :=
  (Matrix.of fun a b : Fin k => row q (I a + J b)).det

private theorem minor2_away (q i₀ i₁ j₀ j₁ : ℕ)
    (hi : i₀ < i₁) (hj : j₀ < j₁) (h0 : 1 ≤ i₀ + j₀) :
    let P := row q (i₀ + j₀) * row q (i₁ + j₁) - row q (i₀ + j₁) * row q (i₁ + j₀)
    (∀ d < 3, P.coeff d = 0) ∧ 0 < P.coeff 3 := by
  intro P
  have hi0j1 : 1 ≤ i₀ + j₁ := by omega
  have hi1j0 : 1 ≤ i₁ + j₀ := by omega
  have hi1j1 : 1 ≤ i₁ + j₁ := by omega
  have h00_0 := row_coeff_zero_of_pos q (i₀ + j₀) h0
  have h01_0 := row_coeff_zero_of_pos q (i₀ + j₁) hi0j1
  have h10_0 := row_coeff_zero_of_pos q (i₁ + j₀) hi1j0
  have h11_0 := row_coeff_zero_of_pos q (i₁ + j₁) hi1j1
  have h00_1 := row_coeff_one_of_pos q (i₀ + j₀) h0
  have h01_1 := row_coeff_one_of_pos q (i₀ + j₁) hi0j1
  have h10_1 := row_coeff_one_of_pos q (i₁ + j₀) hi1j0
  have h11_1 := row_coeff_one_of_pos q (i₁ + j₁) hi1j1
  refine ⟨fun d hd => ?_, ?_⟩
  · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · simp [P, h00_0, h11_0, h01_0, h10_0]
    · simp [P, prod2_coeff_one, h00_0, h11_0, h01_0, h10_0]
    · simp [P, prod2_coeff_two, h00_0, h11_0, h01_0, h10_0, h00_1, h11_1, h01_1, h10_1]
  · have hc3 : P.coeff 3 =
        a1 q (i₁ + j₁) - a1 q (i₁ + j₀) - a1 q (i₀ + j₁) + a1 q (i₀ + j₀) := by
      simp only [P, Polynomial.coeff_sub,
        prod2_coeff_three _ _ h00_0 h11_0, prod2_coeff_three _ _ h01_0 h10_0,
        h00_1, h11_1, h01_1, h10_1, row_coeff_two]
      ring
    rw [hc3, mixed_diff_eq_sum_h1 q hi.le hj.le]
    have hterm_pos : ∀ u ∈ Finset.Ico i₀ i₁, ∀ v ∈ Finset.Ico j₀ j₁, 0 < h1 q (u + v) := by
      intro u hu v hv
      have hu0 : i₀ ≤ u := (Finset.mem_Ico.mp hu).1
      have hv0 : j₀ ≤ v := (Finset.mem_Ico.mp hv).1
      obtain ⟨t, ht⟩ : ∃ t, u + v = t + 1 := ⟨u + v - 1, by omega⟩
      rw [ht, h1_succ]
      exact h_pos q t
    exact Finset.sum_pos (fun u hu => Finset.sum_pos (hterm_pos u hu) ⟨j₀, Finset.mem_Ico.mpr ⟨le_rfl, hj⟩⟩)
      ⟨i₀, Finset.mem_Ico.mpr ⟨le_rfl, hi⟩⟩

theorem theorem_1_order2_away (q : ℕ) (I J : Fin 2 → ℕ)
    (hI : I 0 < I 1) (hJ : J 0 < J 1) (h0 : 1 ≤ I 0 + J 0) :
    (∀ d < 3, (hankelMinor q I J).coeff d = 0) ∧ 0 < (hankelMinor q I J).coeff 3 := by
  have hdet : hankelMinor q I J =
      row q (I 0 + J 0) * row q (I 1 + J 1) - row q (I 0 + J 1) * row q (I 1 + J 0) := by
    simp [hankelMinor, Matrix.det_fin_two]
  rw [hdet]
  exact minor2_away q (I 0) (I 1) (J 0) (J 1) hI hJ h0

theorem theorem_1_order2_corner (q : ℕ) (I J : Fin 2 → ℕ)
    (hI : I 0 < I 1) (hJ : J 0 < J 1) (hI0 : I 0 = 0) (hJ0 : J 0 = 0) :
    (hankelMinor q I J).coeff 0 = 0 ∧ (hankelMinor q I J).coeff 1 = 1 := by
  have hdet : hankelMinor q I J =
      row q (I 1 + J 1) - row q (J 1) * row q (I 1) := by
    simp [hankelMinor, Matrix.det_fin_two, hI0, hJ0, row_zero]
  have hI1 : 1 ≤ I 1 := by omega
  have hJ1 : 1 ≤ J 1 := by omega
  have hI1J1 : 1 ≤ I 1 + J 1 := by omega
  rw [hdet]
  constructor
  · rw [Polynomial.coeff_sub, row_coeff_zero_of_pos _ _ hI1J1,
      prod2_coeff_zero _ _ (row_coeff_zero_of_pos _ _ hJ1) (row_coeff_zero_of_pos _ _ hI1),
      sub_zero]
  · rw [Polynomial.coeff_sub, row_coeff_one_of_pos _ _ hI1J1,
      prod2_coeff_one _ _ (row_coeff_zero_of_pos _ _ hJ1) (row_coeff_zero_of_pos _ _ hI1),
      sub_zero]

theorem theorem_1_order3_away (q : ℕ) (I J : Fin 3 → ℕ)
    (hI01 : I 0 < I 1) (hI12 : I 1 < I 2) (hJ01 : J 0 < J 1) (hJ12 : J 1 < J 2)
    (h0 : 1 ≤ I 0 + J 0) :
    (∀ d < 5, (hankelMinor q I J).coeff d = 0) ∧ (hankelMinor q I J).coeff 5 < 0 := by
  have hpos_ij : ∀ a b : Fin 3, 1 ≤ I a + J b := fun a b => by
    have ha : I 0 ≤ I a := by
      match a with | 0 => exact le_rfl | 1 => exact hI01.le | 2 => exact (hI01.trans hI12).le
    have hb : J 0 ≤ J b := by
      match b with | 0 => exact le_rfl | 1 => exact hJ01.le | 2 => exact (hJ01.trans hJ12).le
    omega
  have hz : ∀ a b : Fin 3, (row q (I a + J b)).coeff 0 = 0 := fun a b =>
    row_coeff_zero_of_pos q _ (hpos_ij a b)
  have ho : ∀ a b : Fin 3, (row q (I a + J b)).coeff 1 = 1 := fun a b =>
    row_coeff_one_of_pos q _ (hpos_ij a b)
  have hdet : hankelMinor q I J =
      row q (I 0 + J 0) * row q (I 1 + J 1) * row q (I 2 + J 2) +
      row q (I 0 + J 1) * row q (I 1 + J 2) * row q (I 2 + J 0) +
      row q (I 0 + J 2) * row q (I 1 + J 0) * row q (I 2 + J 1) -
      row q (I 0 + J 2) * row q (I 1 + J 1) * row q (I 2 + J 0) -
      row q (I 0 + J 1) * row q (I 1 + J 0) * row q (I 2 + J 2) -
      row q (I 0 + J 0) * row q (I 1 + J 2) * row q (I 2 + J 1) := by
    simp only [hankelMinor, Matrix.det_fin_three, Matrix.of_apply]
    ring
  constructor
  · intro d hd
    have hlt4 : d < 3 ∨ d = 3 ∨ d = 4 := by omega
    rcases hlt4 with hd3 | rfl | rfl
    · rw [hdet]
      simp [prod3_coeff_lt_three, hz, hd3]
    · rw [hdet]
      simp [prod3_coeff_three, hz, ho]
    · rw [hdet]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
        prod3_coeff_four _ _ _ (hz _ _) (hz _ _) (hz _ _) (ho _ _) (ho _ _) (ho _ _)]
      ring
  · set G00 := a1 q (I 1 + J 1) - a1 q (I 1 + J 0) - a1 q (I 0 + J 1) + a1 q (I 0 + J 0)
    set G01 := a1 q (I 1 + J 2) - a1 q (I 1 + J 1) - a1 q (I 0 + J 2) + a1 q (I 0 + J 1)
    set G10 := a1 q (I 2 + J 1) - a1 q (I 2 + J 0) - a1 q (I 1 + J 1) + a1 q (I 1 + J 0)
    set G11 := a1 q (I 2 + J 2) - a1 q (I 2 + J 1) - a1 q (I 1 + J 2) + a1 q (I 1 + J 1)
    have hc5 : (hankelMinor q I J).coeff 5 = G00 * G11 - G01 * G10 := by
      rw [hdet]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
        prod3_coeff_five _ _ _ (hz _ _) (hz _ _) (hz _ _) (ho _ _) (ho _ _) (ho _ _),
        row_coeff_two]
      dsimp only [G00, G01, G10, G11]
      ring
    have hG00 : G00 = ∑ u ∈ Finset.Ico (I 0) (I 1), ∑ v ∈ Finset.Ico (J 0) (J 1), h1 q (u + v) :=
      mixed_diff_eq_sum_h1 q hI01.le hJ01.le
    have hG01 : G01 = ∑ u ∈ Finset.Ico (I 0) (I 1), ∑ v ∈ Finset.Ico (J 1) (J 2), h1 q (u + v) :=
      mixed_diff_eq_sum_h1 q hI01.le hJ12.le
    have hG10 : G10 = ∑ u ∈ Finset.Ico (I 1) (I 2), ∑ v ∈ Finset.Ico (J 0) (J 1), h1 q (u + v) :=
      mixed_diff_eq_sum_h1 q hI12.le hJ01.le
    have hG11 : G11 = ∑ u ∈ Finset.Ico (I 1) (I 2), ∑ v ∈ Finset.Ico (J 1) (J 2), h1 q (u + v) :=
      mixed_diff_eq_sum_h1 q hI12.le hJ12.le
    rw [hc5, hG00, hG11, hG01, hG10]
    have hprod1 :
        (∑ u₀ ∈ Finset.Ico (I 0) (I 1), ∑ v₀ ∈ Finset.Ico (J 0) (J 1), h1 q (u₀ + v₀)) *
        (∑ u₁ ∈ Finset.Ico (I 1) (I 2), ∑ v₁ ∈ Finset.Ico (J 1) (J 2), h1 q (u₁ + v₁)) =
        ∑ u₀ ∈ Finset.Ico (I 0) (I 1), ∑ v₀ ∈ Finset.Ico (J 0) (J 1),
          ∑ u₁ ∈ Finset.Ico (I 1) (I 2), ∑ v₁ ∈ Finset.Ico (J 1) (J 2),
            h1 q (u₀ + v₀) * h1 q (u₁ + v₁) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hprod2 :
        (∑ u₀ ∈ Finset.Ico (I 0) (I 1), ∑ v₁ ∈ Finset.Ico (J 1) (J 2), h1 q (u₀ + v₁)) *
        (∑ u₁ ∈ Finset.Ico (I 1) (I 2), ∑ v₀ ∈ Finset.Ico (J 0) (J 1), h1 q (u₁ + v₀)) =
        ∑ u₀ ∈ Finset.Ico (I 0) (I 1), ∑ v₀ ∈ Finset.Ico (J 0) (J 1),
          ∑ u₁ ∈ Finset.Ico (I 1) (I 2), ∑ v₁ ∈ Finset.Ico (J 1) (J 2),
            h1 q (u₀ + v₁) * h1 q (u₁ + v₀) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₀ _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.Ico (J 1) (J 2)) (t := Finset.Ico (J 0) (J 1))]
      rw [Finset.sum_comm]
    rw [hprod1, hprod2]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_neg (fun u₀ hu₀ => Finset.sum_neg (fun v₀ hv₀ =>
      Finset.sum_neg (fun u₁ hu₁ => Finset.sum_neg (fun v₁ hv₁ => ?_)
        ⟨J 1, Finset.mem_Ico.mpr ⟨le_rfl, hJ12⟩⟩)
      ⟨I 1, Finset.mem_Ico.mpr ⟨le_rfl, hI12⟩⟩)
      ⟨J 0, Finset.mem_Ico.mpr ⟨le_rfl, hJ01⟩⟩)
      ⟨I 0, Finset.mem_Ico.mpr ⟨le_rfl, hI01⟩⟩
    have hu0_ge : I 0 ≤ u₀ := (Finset.mem_Ico.mp hu₀).1
    have hu0_lt : u₀ < I 1 := (Finset.mem_Ico.mp hu₀).2
    have hu1_ge : I 1 ≤ u₁ := (Finset.mem_Ico.mp hu₁).1
    have hv0_ge : J 0 ≤ v₀ := (Finset.mem_Ico.mp hv₀).1
    have hv0_lt : v₀ < J 1 := (Finset.mem_Ico.mp hv₀).2
    have hv1_ge : J 1 ≤ v₁ := (Finset.mem_Ico.mp hv₁).1
    exact h1_minor_neg q (by omega) (by omega) (by omega)

theorem theorem_1_order3_corner (q : ℕ) (I J : Fin 3 → ℕ)
    (hI01 : I 0 < I 1) (hI12 : I 1 < I 2) (hJ01 : J 0 < J 1) (hJ12 : J 1 < J 2)
    (hI0 : I 0 = 0) (hJ0 : J 0 = 0) :
    (∀ d < 3, (hankelMinor q I J).coeff d = 0) ∧ 0 < (hankelMinor q I J).coeff 3 := by
  let M0 := row q (I 1 + J 1) * row q (I 2 + J 2) - row q (I 1 + J 2) * row q (I 2 + J 1)
  let M1 := row q (I 1 + 0) * row q (I 2 + J 2) - row q (I 1 + J 2) * row q (I 2 + 0)
  let M2 := row q (I 1 + 0) * row q (I 2 + J 1) - row q (I 1 + J 1) * row q (I 2 + 0)
  have hdet : hankelMinor q I J =
      M0 - row q (J 1) * M1 + row q (J 2) * M2 := by
    simp only [hankelMinor, Matrix.det_fin_three, Matrix.of_apply, hI0, hJ0, zero_add, add_zero,
      row_zero, M0, M1, M2]
    ring
  have hM0 := minor2_away q (I 1) (I 2) (J 1) (J 2) hI12 hJ12 (by omega)
  have hM1 := minor2_away q (I 1) (I 2) 0 (J 2) hI12 (by omega) (by omega)
  have hM2 := minor2_away q (I 1) (I 2) 0 (J 1) hI12 (by omega) (by omega)
  have hzJ1 := row_coeff_zero_of_pos q (J 1) (by omega)
  have hzJ2 := row_coeff_zero_of_pos q (J 2) (by omega)
  have hrem1 : ∀ d ≤ 3, (row q (J 1) * M1).coeff d = 0 := fun d hd =>
    mul_coeff_le_three_eq_zero _ _ hzJ1 (hM1.1 0 (by omega)) (hM1.1 1 (by omega)) (hM1.1 2 (by omega)) hd
  have hrem2 : ∀ d ≤ 3, (row q (J 2) * M2).coeff d = 0 := fun d hd =>
    mul_coeff_le_three_eq_zero _ _ hzJ2 (hM2.1 0 (by omega)) (hM2.1 1 (by omega)) (hM2.1 2 (by omega)) hd
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [hdet, Polynomial.coeff_add, Polynomial.coeff_sub, hM0.1 d hd, hrem1 d (by omega), hrem2 d (by omega)]
    ring
  · rw [hdet, Polynomial.coeff_add, Polynomial.coeff_sub, hrem1 3 le_rfl, hrem2 3 le_rfl,
      sub_zero, add_zero]
    exact hM0.2

private theorem h_r3 (n : ℕ) : h 0 n = 2 ^ (n + 4) - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [h_step 0 n, ih]
    have hb : bin (N 0 n) 0 = 1 := by simp [bin]
    rw [hb, show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]
    ring

theorem order3_consecutive_r3 (n : ℕ) : ((window 0 n).det).coeff 5 = -(2 ^ (n + 4)) := by
  rw [window_coeff_five, h_r3 n, h_r3 (n + 1), h_r3 (n + 2)]
  have h1 : (2 : ℤ) ^ (n + 1 + 4) = 2 * 2 ^ (n + 4) := by
    rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]; ring
  have h2 : (2 : ℤ) ^ (n + 2 + 4) = 4 * 2 ^ (n + 4) := by
    rw [show n + 2 + 4 = (n + 4) + 2 by omega, pow_add]; ring
  rw [h1, h2]
  ring

#print axioms negative_fifth_coefficient
#print axioms theorem_1_order2_away
#print axioms theorem_1_order2_corner
#print axioms theorem_1_order3_away
#print axioms theorem_1_order3_corner
#print axioms order3_consecutive_r3

end StirlingWitness
