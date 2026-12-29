> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-497105-lean

Standalone, zero-import Lean `4.37.1` partial formalization for MathOverflow `497105` (`google-deepmind/formal-conjectures#12882`): *"Is `gcd(2^n - 5, 3^n - 7) = 1` for every positive integer `n`?"*

- **File:** `MO497105.lean` (`245` lines, `11,129` bytes)
- **SHA256:** `72c8c61e54fae72d2a8b727874c1a0764370dad40a878e91a9d9227b7cdf5f7e`
- **Dependencies:** None (zero Mathlib, zero Std, zero `set_option`, zero `sorry` placeholders, zero `native_decide`)
- **Author:** [@staccoverflow](https://x.com/staccoverflow)
- **License:** MIT

## Build & Verify

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO497105.lean
```

Compiles with exit code `0`, `0` errors, `0` warnings.

## Proved Theorems (`namespace MO497105`)

Rules out all `18` primes `p <= 61` from dividing `gcd(2^n - 5, 3^n - 7)` for ALL `n >= 1`:

### Zero Axioms (`2/8` headline + 13 additional prime certificates)
- `check_p11` through `check_p61` (14 primes verified via `checkModulus`).
- `example_ten`: `Int.gcd (2^10 - 5) (3^10 - 7) = 1`.

### `[propext]` (`1/8`)
- `powMod_eq`: structural `powMod b n m = b^n % m`.

### Standard 3 Axioms `[propext, Classical.choice, Quot.sound]` (`5/8`)
- `powMod_mod_period`: exact periodicity reduction for modular exponentiation.
- `checkModulus_sound`: soundness of the single-pass period + no-hit certificate checker.
- `int_dvd_imp_mod_eq`: integer divisibility bridge to `b^n % p = c % p`.
- `no_prime_div_2_3_5_7`: none of `2, 3, 5, 7` divides both `2^n - 5` and `3^n - 7` for any `n >= 1`.
- `no_prime_div_11_to_61`: none of the `14` primes in `[11, 61]` divides both `2^n - 5` and `3^n - 7` for any `n : Nat`.

## Scope (Honest)

The full MathOverflow `497105` question remains open.
