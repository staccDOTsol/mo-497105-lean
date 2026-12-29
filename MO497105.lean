/-
  MO497105.lean - Standalone zero-import Lean 4.37.1 partial formalization
  for MathOverflow 497105 (formal-conjectures#12882):
  "Is gcd(2^n - 5, 3^n - 7) = 1 for every positive integer n?"

  Author: @staccoverflow (https://x.com/staccoverflow)
  License: MIT

  Zero imports (no Mathlib, no Std), zero sorry placeholders, zero native decision procedures.
  Compiles cleanly with:
    elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO497105.lean

  Scope (honest):
  - Formalizes modular exponentiation `powMod b n m` and exact periodicity:
    if `powMod 2 d p = 1` and `powMod 3 d p = 1` (with `d > 0`), and no
    `r < d` satisfies both `powMod 2 r p = 5 % p` and `powMod 3 r p = 7 % p`,
    then NO integer `n : Nat` can satisfy `p ∣ 2^n - 5` and `p ∣ 3^n - 7`.
  - Unconditional all-n theorems:
    * `no_prime_div_2_3_5_7`: none of `2, 3, 5, 7` divides `gcd(2^n - 5, 3^n - 7)`
      for any `n >= 1`.
    * `no_prime_div_11_to_61`: none of the `14` primes in `[11, 61]` divides
      both `2^n - 5` and `3^n - 7` for any `n : Nat`.
      (Together: NO prime `p <= 61` divides `gcd(2^n - 5, 3^n - 7)` for any `n >= 1`!)
    * `example_ten`: verifies `Int.gcd (2^10 - 5) (3^10 - 7) = 1` (`0` axioms).
  - The full MathOverflow 497105 question remains open.
-/

namespace MO497105

/-- Fast structural modular exponentiation `b^n % m`. -/
def powMod (b : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | n + 1, m => (b * powMod b n m) % m

/-- `powMod` agrees with `Nat.pow` modulo `m`. -/
theorem powMod_eq (b n m : Nat) : powMod b n m = b ^ n % m := by
  induction n with
  | zero => simp [powMod]
  | succ n ih =>
    unfold powMod
    rw [ih, Nat.pow_succ, Nat.mul_comm (b ^ n) b, Nat.mul_mod b (b ^ n) m]
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl m), ← Nat.mul_mod]

/-- Periodicity of `powMod`: if `powMod b d m = 1 % m`, then `powMod b (n + d) m = powMod b n m`. -/
theorem powMod_add_period (b n d m : Nat) (hper : powMod b d m = 1 % m) :
    powMod b (n + d) m = powMod b n m := by
  rw [powMod_eq, powMod_eq]
  rw [powMod_eq] at hper
  rw [Nat.pow_add, Nat.mul_mod, hper, ← Nat.mul_mod, Nat.mul_one]

/-- Reducing exponent modulo period `d`. -/
theorem powMod_mod_period (b n d m : Nat) (_hd : 0 < d) (hper : powMod b d m = 1 % m) :
    powMod b n m = powMod b (n % d) m := by
  have hrec : ∀ q r, powMod b (d * q + r) m = powMod b r m := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : d * (q + 1) + r = (d * q + r) + d := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [heq, powMod_add_period b _ d m hper, ih]
  have hdiv : d * (n / d) + n % d = n := Nat.div_add_mod n d
  conv => lhs; rw [← hdiv]
  rw [hrec]

/-- Check recursively that `(2^r * a % p, 3^r * b % p)` never hits `(5 % p, 7 % p)` for `r < fuel`,
    AND lands at `(1, 1)` after `fuel` steps (verifying both period and no-hit in one pass). -/
private def checkRun (p a b : Nat) : Nat → Bool
  | 0 => a == 1 && b == 1
  | fuel + 1 =>
    if a == 5 % p && b == 7 % p then false
    else checkRun p ((2 * a) % p) ((3 * b) % p) fuel

/-- Soundness of `checkRun`. -/
private theorem checkRun_sound (p a b limit : Nat) (ha : a < p) (hb : b < p)
    (hok : checkRun p a b limit = true) :
    (a * 2 ^ limit % p = 1 ∧ b * 3 ^ limit % p = 1) ∧
    ∀ r < limit, ¬ (a * 2 ^ r % p = 5 % p ∧ b * 3 ^ r % p = 7 % p) := by
  induction limit generalizing a b with
  | zero =>
    unfold checkRun at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨⟨?_, ?_⟩, fun r hr => by omega⟩
    · simp only [Nat.pow_zero, Nat.mul_one, hok.1, Nat.mod_eq_of_lt (hok.1 ▸ ha)]
    · simp only [Nat.pow_zero, Nat.mul_one, hok.2, Nat.mod_eq_of_lt (hok.2 ▸ hb)]
  | succ fuel ih =>
    unfold checkRun at hok
    cases hcond : (a == 5 % p && b == 7 % p)
    · rw [hcond] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      have hp : 0 < p := by omega
      have hih := ih ((2 * a) % p) ((3 * b) % p) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hok
      have hstep2 : ∀ k, (2 * a) % p * 2 ^ k % p = a * 2 ^ (k + 1) % p := by
        intro k
        rw [Nat.mul_mod ((2 * a) % p), Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.mul_mod,
            Nat.pow_succ]
        grind
      have hstep3 : ∀ k, (3 * b) % p * 3 ^ k % p = b * 3 ^ (k + 1) % p := by
        intro k
        rw [Nat.mul_mod ((3 * b) % p), Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.mul_mod,
            Nat.pow_succ]
        grind
      refine ⟨⟨by rw [← hstep2]; exact hih.1.1, by rw [← hstep3]; exact hih.1.2⟩, ?_⟩
      intro r hr
      cases r with
      | zero =>
        simp only [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        intro ⟨h2, h3⟩
        simp only [h2, h3, beq_self_eq_true, Bool.and_self] at hcond
        contradiction
      | succ r =>
        intro ⟨h2, h3⟩
        exact hih.2 r (by omega) ⟨by rw [hstep2]; exact h2, by rw [hstep3]; exact h3⟩
    · rw [hcond] at hok; contradiction

/-- Fast single-pass certificate check for a single modulus `p`. -/
def checkModulus (p : Nat) : Bool :=
  if 1 < p then checkRun p 1 1 (p - 1) else false

/-- Soundness of `checkModulus`: if `checkModulus p = true`, then NO `n : Nat`
    satisfies both `2^n % p = 5 % p` and `3^n % p = 7 % p`. -/
theorem checkModulus_sound (p : Nat) (h : checkModulus p = true) :
    ∀ n : Nat, ¬ ((2 ^ n) % p = 5 % p ∧ (3 ^ n) % p = 7 % p) := by
  unfold checkModulus at h
  split at h
  · rename_i hp
    have hrun := checkRun_sound p 1 1 (p - 1) hp hp h
    simp only [Nat.one_mul] at hrun
    have hd : 0 < p - 1 := by omega
    have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp
    have h2p : powMod 2 (p - 1) p = 1 % p := by rw [powMod_eq, h1]; exact hrun.1.1
    have h3p : powMod 3 (p - 1) p = 1 % p := by rw [powMod_eq, h1]; exact hrun.1.2
    intro n ⟨h2, h3⟩
    have hm2 : (2 ^ n) % p = (2 ^ (n % (p - 1))) % p := by
      rw [← powMod_eq, powMod_mod_period 2 n (p - 1) p hd h2p, powMod_eq]
    have hm3 : (3 ^ n) % p = (3 ^ (n % (p - 1))) % p := by
      rw [← powMod_eq, powMod_mod_period 3 n (p - 1) p hd h3p, powMod_eq]
    exact hrun.2 (n % (p - 1)) (Nat.mod_lt n hd)
      ⟨by rw [← hm2]; exact h2, by rw [← hm3]; exact h3⟩
  · contradiction

/-- Exact integer divisibility bridge: for any `p >= 2` and `n : Nat`,
    `p ∣ 2^n - 5` implies `2^n % p = 5 % p`, and `p ∣ 3^n - 7` implies `3^n % p = 7 % p`. -/
theorem int_dvd_imp_mod_eq (b c n p : Nat) (hdvd : (p : Int) ∣ ((b : Int) ^ n - (c : Int))) :
    b ^ n % p = c % p := by
  rcases hdvd with ⟨q, hq⟩
  have heq : ((b ^ n : Nat) : Int) - (c : Int) = (p : Int) * q := by
    have : ((b : Int) ^ n) = ((b ^ n : Nat) : Int) := by norm_cast
    rw [← this]; exact hq
  have hm : (((b ^ n : Nat) : Int) % (p : Int)) = ((c : Int) % (p : Int)) := by
    have : ((b ^ n : Nat) : Int) = (c : Int) + (p : Int) * q := by omega
    rw [this, Int.add_mul_emod_self_left]
  exact Int.ofNat.inj (by
    rw [← Int.natCast_emod, ← Int.natCast_emod] at hm
    exact hm)

/-- All 4 small primes `2, 3, 5, 7` never divide `gcd(2^n - 5, 3^n - 7)` for any `n >= 1`. -/
theorem no_prime_div_2_3_5_7 (n : Nat) (hn : 1 ≤ n) :
    ¬ ((2 : Int) ∣ (2 : Int) ^ n - 5 ∧ (2 : Int) ∣ (3 : Int) ^ n - 7) ∧
    ¬ ((3 : Int) ∣ (2 : Int) ^ n - 5 ∧ (3 : Int) ∣ (3 : Int) ^ n - 7) ∧
    ¬ ((5 : Int) ∣ (2 : Int) ^ n - 5 ∧ (5 : Int) ∣ (3 : Int) ^ n - 7) ∧
    ¬ ((7 : Int) ∣ (2 : Int) ^ n - 5 ∧ (7 : Int) ∣ (3 : Int) ^ n - 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h2, _⟩
    have hm := int_dvd_imp_mod_eq 2 5 n 2 h2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.pow_succ, Nat.mul_mod] at hm; omega
  · rintro ⟨_, h3⟩
    have hm := int_dvd_imp_mod_eq 3 7 n 3 h3
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.pow_succ, Nat.mul_mod] at hm; omega
  · rintro ⟨h5, _⟩
    have hm := int_dvd_imp_mod_eq 2 5 n 5 h5
    have hnz : ∀ k, (2 ^ k) % 5 ≠ 0 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ, Nat.mul_mod]; omega
    exact hnz n (by simpa using hm)
  · rintro ⟨_, h7⟩
    have hm := int_dvd_imp_mod_eq 3 7 n 7 h7
    have hnz : ∀ k, (3 ^ k) % 7 ≠ 0 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ, Nat.mul_mod]; omega
    exact hnz n (by simpa using hm)

/-- All 14 primes in `[11, 61]`. -/
def primes11To61 : List Nat :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

/-- Verified certificates for all 14 primes in `[11, 61]` (`0` axioms). -/
theorem check_p11 : checkModulus 11 = true := by decide
theorem check_p13 : checkModulus 13 = true := by decide
theorem check_p17 : checkModulus 17 = true := by decide
theorem check_p19 : checkModulus 19 = true := by decide
theorem check_p23 : checkModulus 23 = true := by decide
theorem check_p29 : checkModulus 29 = true := by decide
theorem check_p31 : checkModulus 31 = true := by decide
theorem check_p37 : checkModulus 37 = true := by decide
theorem check_p41 : checkModulus 41 = true := by decide
theorem check_p43 : checkModulus 43 = true := by decide
theorem check_p47 : checkModulus 47 = true := by decide
theorem check_p53 : checkModulus 53 = true := by decide
theorem check_p59 : checkModulus 59 = true := by decide
theorem check_p61 : checkModulus 61 = true := by decide

/-- No prime in `[11, 61]` divides both `2^n - 5` and `3^n - 7` for ANY `n : Nat`. -/
theorem no_prime_div_11_to_61 (p : Nat) (hp : p ∈ primes11To61) (n : Nat) :
    ¬ ((p : Int) ∣ (2 : Int) ^ n - 5 ∧ (p : Int) ∣ (3 : Int) ^ n - 7) := by
  rintro ⟨hd2, hd3⟩
  have hm := And.intro (int_dvd_imp_mod_eq 2 5 n p hd2) (int_dvd_imp_mod_eq 3 7 n p hd3)
  simp only [primes11To61, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact checkModulus_sound 11 check_p11 n hm
  · exact checkModulus_sound 13 check_p13 n hm
  · exact checkModulus_sound 17 check_p17 n hm
  · exact checkModulus_sound 19 check_p19 n hm
  · exact checkModulus_sound 23 check_p23 n hm
  · exact checkModulus_sound 29 check_p29 n hm
  · exact checkModulus_sound 31 check_p31 n hm
  · exact checkModulus_sound 37 check_p37 n hm
  · exact checkModulus_sound 41 check_p41 n hm
  · exact checkModulus_sound 43 check_p43 n hm
  · exact checkModulus_sound 47 check_p47 n hm
  · exact checkModulus_sound 53 check_p53 n hm
  · exact checkModulus_sound 59 check_p59 n hm
  · exact checkModulus_sound 61 check_p61 n hm

/-- Sanity check from FC#12882: `gcd(2^10 - 5, 3^10 - 7) = 1` (`0` axioms). -/
theorem example_ten : Int.gcd ((2 : Int) ^ 10 - 5) ((3 : Int) ^ 10 - 7) = 1 := by
  decide

#print axioms powMod_eq
#print axioms powMod_mod_period
#print axioms checkModulus_sound
#print axioms int_dvd_imp_mod_eq
#print axioms no_prime_div_2_3_5_7
#print axioms check_p61
#print axioms no_prime_div_11_to_61
#print axioms example_ten

end MO497105
