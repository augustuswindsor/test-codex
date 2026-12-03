private def binaryExp : List Bool → ℕ
  | [] => 0
  | b :: bs => binaryExp bs + binaryExp bs + if b then 1 else 0

private def binaryPow (p a : ℕ) : List Bool → ℕ
  | [] => 1
  | b :: bs =>
    (binaryPow p a bs * binaryPow p a bs * (if b then a else 1)) % p

private theorem binaryPow_cast (p a : ℕ) (bs : List Bool) :
    (↑(binaryPow p a bs) : ZMod p) = (↑a : ZMod p) ^ binaryExp bs := by
  induction bs with
  | nil => simp [binaryPow, binaryExp]
  | cons b bs ih =>
      rw [binaryPow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih, binaryExp,
        pow_add, pow_add]
      cases b <;> simp

private theorem checked_pow {p a e r : ℕ} (bits : List Bool)
    (he : binaryExp bits = e) (hr : binaryPow p a bits = r) :
    (↑a : ZMod p)^e = (↑r : ZMod p) := by
  rw [← he, ← binaryPow_cast, hr]

private theorem checked_pow_ne_one {p a e r : ℕ} (bits : List Bool)
    (he : binaryExp bits = e) (hr : binaryPow p a bits = r) (hh : ¬ Nat.ModEq p r 1) :
    (↑a : ZMod p)^e ≠ 1 := by
  intro h
  apply hh
  apply (ZMod.natCast_eq_natCast_iff r 1 p).mp
  rw [← checked_pow bits he hr]
  simpa using h

private theorem same_prime_dvd {d p : ℕ} (hd : Nat.Prime d) (hp : Nat.Prime p)
    (h : d ∣ p) : d = p :=
  ((Nat.dvd_prime hp).mp h).resolve_left hd.ne_one
