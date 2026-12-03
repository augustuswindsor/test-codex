import Mathlib

namespace OMA.S_oeis_a398551
def IsIsolated (p : ℕ) : Prop := p.Prime ∧ ¬ (p - 2).Prime ∧ ¬ (p + 2).Prime
end OMA.S_oeis_a398551

namespace A398551
open OMA.S_oeis_a398551

-- Binary modular exponentiation, for kernel-checked Lucas primality certificates.
set_option maxRecDepth 8000
set_option maxHeartbeats 0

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

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_7069 : Nat.Prime 7069 := by
  apply lucas_primality 7069 ((2 : ℕ) : ZMod 7069)
  · exact checked_pow (r := 1) [false, false, true, true, true, false, false, true, true, true, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7069 : ℕ) - 1 = (2 * (2 * (3 * (19 * 31)))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7068) [false, true, true, true, false, false, true, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7068) [false, true, true, true, false, false, true, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 5028) [false, false, true, false, true, true, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 19 := ((Nat.dvd_prime prime_19).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4900) [false, false, true, false, true, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 31 := ((Nat.dvd_prime prime_31).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 822) [false, false, true, false, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_3511 : Nat.Prime 3511 := by
  apply lucas_primality 3511 ((7 : ℕ) : ZMod 3511)
  · exact checked_pow (r := 1) [false, true, true, false, true, true, false, true, true, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (3511 : ℕ) - 1 = (2 * (3 * (3 * (3 * (5 * 13))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 3510) [true, true, false, true, true, false, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 2754) [false, true, false, false, true, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 2754) [false, true, false, false, true, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 2754) [false, true, false, false, true, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1800) [false, true, true, true, true, true, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 13 := ((Nat.dvd_prime prime_13).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 494) [false, true, true, true, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_23497 : Nat.Prime 23497 := by
  apply lucas_primality 23497 ((5 : ℕ) : ZMod 23497)
  · exact checked_pow (r := 1) [false, false, false, true, false, false, true, true, true, true, false, true, true, false, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (23497 : ℕ) - 1 = (2 * (2 * (2 * (3 * (11 * 89))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 23496) [false, false, true, false, false, true, true, true, true, false, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 23496) [false, false, true, false, false, true, true, true, true, false, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 23496) [false, false, true, false, false, true, true, true, true, false, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 23231) [false, false, false, true, true, false, false, true, false, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 11 := ((Nat.dvd_prime prime_11).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 16954) [false, false, false, true, true, false, true, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 89 := ((Nat.dvd_prime prime_89).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 20346) [false, false, false, true, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7919804833 : Nat.Prime 7919804833 := by
  apply lucas_primality 7919804833 ((7 : ℕ) : ZMod 7919804833)
  · exact checked_pow (r := 1) [false, false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7919804833 : ℕ) - 1 = (2 * (2 * (2 * (2 * (2 * (3 * (3511 * 23497))))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919804832) [false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919804832) [false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919804832) [false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919804832) [false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919804832) [false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7878636708) [false, false, false, false, false, true, true, true, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, true, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3511 := ((Nat.dvd_prime prime_3511).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 966245701) [false, false, false, false, false, true, true, false, true, true, false, true, false, true, true, false, false, true, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 23497 := ((Nat.dvd_prime prime_23497).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7227948213) [false, false, false, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_6621911 : Nat.Prime 6621911 := by
  apply lucas_primality 6621911 ((7 : ℕ) : ZMod 6621911)
  · exact checked_pow (r := 1) [false, true, true, false, true, false, true, true, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (6621911 : ℕ) - 1 = (2 * (5 * (31 * (41 * 521)))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 6621910) [true, true, false, true, false, true, true, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 10713) [false, true, true, true, true, false, true, false, true, false, true, false, true, true, false, false, false, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 31 := ((Nat.dvd_prime prime_31).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 5517971) [false, true, false, true, false, true, true, false, false, true, false, false, false, false, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 41 := ((Nat.dvd_prime prime_41).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1617862) [false, true, true, false, false, true, true, true, false, true, true, false, true, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 521 := ((Nat.dvd_prime prime_521).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 3983622) [false, true, true, false, false, true, false, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7919805557 : Nat.Prime 7919805557 := by
  apply lucas_primality 7919805557 ((2 : ℕ) : ZMod 7919805557)
  · exact checked_pow (r := 1) [false, false, true, false, true, true, true, false, false, false, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7919805557 : ℕ) - 1 = (2 * (2 * (13 * (23 * 6621911)))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919805556) [false, true, false, true, true, true, false, false, false, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919805556) [false, true, false, true, true, true, false, false, false, true, false, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 13 := ((Nat.dvd_prime prime_13).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 5269750900) [false, false, true, false, false, false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 23 := ((Nat.dvd_prime prime_23).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7341086605) [false, false, true, true, false, true, false, true, true, true, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 6621911 := ((Nat.dvd_prime prime_6621911).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1943673616) [false, false, true, true, false, true, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_9124201 : Nat.Prime 9124201 := by
  apply lucas_primality 9124201 ((17 : ℕ) : ZMod 9124201)
  · exact checked_pow (r := 1) [false, false, false, true, false, true, true, false, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (9124201 : ℕ) - 1 = (2 * (2 * (2 * (3 * (3 * (5 * (5 * (37 * 137)))))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 9124200) [false, false, true, false, true, true, false, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 9124200) [false, false, true, false, true, true, false, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 9124200) [false, false, true, false, true, true, false, true, false, false, true, true, true, false, false, true, true, false, true, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 6628307) [false, false, false, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 6628307) [false, false, false, true, true, true, true, false, false, false, false, true, false, true, true, false, false, true, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7370566) [false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, true, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7370566) [false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, true, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 37 := ((Nat.dvd_prime prime_37).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1081368) [false, false, false, true, false, false, true, false, true, true, false, false, false, false, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 137 := ((Nat.dvd_prime prime_137).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1901567) [false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7919806469 : Nat.Prime 7919806469 := by
  apply lucas_primality 7919806469 ((2 : ℕ) : ZMod 7919806469)
  · exact checked_pow (r := 1) [false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7919806469 : ℕ) - 1 = (2 * (2 * (7 * (31 * 9124201)))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806468) [false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806468) [false, true, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 7 := ((Nat.dvd_prime prime_7).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 2493172334) [false, false, true, true, true, false, true, true, false, true, true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 31 := ((Nat.dvd_prime prime_31).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 64479304) [false, false, true, true, true, true, true, false, true, true, true, false, false, false, true, false, false, true, false, true, true, true, false, false, true, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 9124201 := ((Nat.dvd_prime prime_9124201).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 3270638624) [false, false, true, false, false, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_3191 : Nat.Prime 3191 := by
  apply lucas_primality 3191 ((11 : ℕ) : ZMod 3191)
  · exact checked_pow (r := 1) [false, true, true, false, true, true, true, false, false, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (3191 : ℕ) - 1 = (2 * (5 * (11 * 29))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 3190) [true, true, false, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1330) [false, true, true, true, true, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 11 := ((Nat.dvd_prime prime_11).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1024) [false, true, false, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 29 := ((Nat.dvd_prime prime_29).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1079) [false, true, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7919806721 : Nat.Prime 7919806721 := by
  apply lucas_primality 7919806721 ((6 : ℕ) : ZMod 7919806721)
  · exact checked_pow (r := 1) [false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7919806721 : ℕ) - 1 = (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (5 * (7 * (277 * 3191))))))))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919806720) [false, false, false, false, false, false, false, true, false, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 3327012226) [false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, true, false, false, true, true, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 7 := ((Nat.dvd_prime prime_7).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 2471139976) [false, false, false, false, false, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 277 := ((Nat.dvd_prime prime_277).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 292645827) [false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, false, true, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3191 := ((Nat.dvd_prime prime_3191).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 464930959) [false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, true, true, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_4937 : Nat.Prime 4937 := by
  apply lucas_primality 4937 ((3 : ℕ) : ZMod 4937)
  · exact checked_pow (r := 1) [false, false, false, true, false, false, true, false, true, true, false, false, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (4937 : ℕ) - 1 = (2 * (2 * (2 * 617))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4936) [false, false, true, false, false, true, false, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4936) [false, false, true, false, false, true, false, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4936) [false, false, true, false, false, true, false, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 617 := ((Nat.dvd_prime prime_617).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1624) [false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7919807039 : Nat.Prime 7919807039 := by
  apply lucas_primality 7919807039 ((11 : ℕ) : ZMod 7919807039)
  · exact checked_pow (r := 1) [false, true, true, true, true, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7919807039 : ℕ) - 1 = (2 * (11 * (13 * (71 * (79 * 4937))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919807038) [true, true, true, true, true, false, false, false, true, false, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 11 := ((Nat.dvd_prime prime_11).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4393455496) [false, true, false, true, true, true, true, false, true, true, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 13 := ((Nat.dvd_prime prime_13).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4493756351) [false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 71 := ((Nat.dvd_prime prime_71).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 3236131915) [false, true, false, false, true, false, true, true, false, false, false, false, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 79 := ((Nat.dvd_prime prime_79).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 575278125) [false, true, false, false, false, true, true, false, false, false, true, false, true, true, false, true, true, false, false, true, true, true, true, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 4937 := ((Nat.dvd_prime prime_4937).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4783750330) [false, true, true, true, false, false, true, false, false, true, false, true, true, true, true, false, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_409081 : Nat.Prime 409081 := by
  apply lucas_primality 409081 ((22 : ℕ) : ZMod 409081)
  · exact checked_pow (r := 1) [false, false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (409081 : ℕ) - 1 = (2 * (2 * (2 * (3 * (5 * (7 * 487)))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 409080) [false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 409080) [false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 409080) [false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 3 := ((Nat.dvd_prime prime_3).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 274017) [false, false, false, true, false, true, false, true, false, false, true, false, true, false, false, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 311010) [false, false, false, true, true, false, false, true, true, true, true, true, true, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 7 := ((Nat.dvd_prime prime_7).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 313938) [false, false, false, true, false, false, true, false, false, false, true, false, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 487 := ((Nat.dvd_prime prime_487).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 390662) [false, false, false, true, false, false, true, false, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_7919808161 : Nat.Prime 7919808161 := by
  apply lucas_primality 7919808161 ((3 : ℕ) : ZMod 7919808161)
  · exact checked_pow (r := 1) [false, false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true] (by decide +kernel) (by decide +kernel)
  · intro d hd hdiv
    rw [show (7919808161 : ℕ) - 1 = (2 * (2 * (2 * (2 * (2 * (5 * (11 * (11 * 409081)))))))) by decide +kernel] at hdiv
    simp only [hd.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h | h
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919808160) [false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919808160) [false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919808160) [false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919808160) [false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 2 := ((Nat.dvd_prime prime_2).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 7919808160) [false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, false, false, false, false, true, true, false, true, true, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 5 := ((Nat.dvd_prime prime_5).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 1001414111) [false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, false, true, false, true, true, false, false, true, true, true, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 11 := ((Nat.dvd_prime prime_11).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4833239293) [false, false, false, false, false, true, true, true, true, true, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 11 := ((Nat.dvd_prime prime_11).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4833239293) [false, false, false, false, false, true, true, true, true, true, true, true, false, false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · have he : d = 409081 := ((Nat.dvd_prime prime_409081).mp h).resolve_left hd.ne_one
      subst d
      exact checked_pow_ne_one (r := 4150788532) [false, false, false, false, false, true, false, true, true, true, false, true, false, false, true]
        (by decide +kernel) (by decide +kernel) (by decide +kernel)


private def lowerTwins : List ℕ := [7919805557, 7919806469, 7919806721, 7919807039, 7919808161]
private theorem lowerTwins_prime (n : ℕ) (h : n ∈ lowerTwins) : Nat.Prime n := by
  simp [lowerTwins] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact prime_7919805557
  · exact prime_7919806469
  · exact prime_7919806721
  · exact prime_7919807039
  · exact prime_7919808161

private def primeFlag (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p.minFac = p)

private def isolatedFlag (p : ℕ) : Bool :=
  primeFlag p && !primeFlag (p - 2) && !primeFlag (p + 2)

private theorem isolatedFlag_true (p : ℕ) : isolatedFlag p = true ↔ IsIsolated p := by
  have hflag (x : ℕ) : primeFlag x = decide x.Prime := by
    by_cases hx : x.Prime
    · have hf := Nat.prime_def_minFac.mp hx
      simp [primeFlag, hx, hf]
    · have hf : ¬ (2 ≤ x ∧ x.minFac = x) := fun h => hx (Nat.prime_def_minFac.mpr h)
      simp [primeFlag, hx, hf]
  simp [isolatedFlag, hflag, IsIsolated, and_assoc]

private def composite (p d : ℕ) : Bool :=
  decide (1 < d ∧ d < p ∧ d ∣ p)

private theorem composite_sound {p d : ℕ} (h : composite p d = true) : ¬ Nat.Prime p := by
  have h' : 1 < d ∧ d < p ∧ d ∣ p := of_decide_eq_true h
  intro hp
  rcases (Nat.dvd_prime hp).mp h'.2.2 with he | he <;> omega

private def checkRow (n p code : ℕ) : Bool :=
  if code = 0 then !isolatedFlag p
  else if code = 1 then lowerTwins.contains (n - p - 2)
  else composite (n - p) code

private theorem checkRow_sound {n p code : ℕ} (h : checkRow n p code = true) :
    ¬ (IsIsolated p ∧ IsIsolated (n - p)) := by
  intro hw
  by_cases h0 : code = 0
  · have hi := (isolatedFlag_true p).mpr hw.1
    simp [checkRow, h0, hi] at h
  · by_cases h1 : code = 1
    · have hm : n - p - 2 ∈ lowerTwins := by simpa [checkRow, h0, h1] using h
      exact hw.2.2.1 (lowerTwins_prime _ hm)
    · exact composite_sound (d := code) (by simpa [checkRow, h0, h1] using h) hw.2.1

private def checkBlock (n start : ℕ) : List ℕ → Bool
  | [] => true
  | code :: tail => checkRow n start code && checkBlock n (start + 1) tail

private def Covered (n a b : ℕ) : Prop :=
  ∀ p, a ≤ p → p < b → ¬ (IsIsolated p ∧ IsIsolated (n - p))

private theorem block_sound {n : ℕ} (codes : List ℕ) (start : ℕ)
    (h : checkBlock n start codes = true) : Covered n start (start + codes.length) := by
  induction codes generalizing start with
  | nil =>
      intro p hlo hhi
      simp only [List.length_nil, Nat.add_zero] at hhi
      omega
  | cons code tail ih =>
      simp only [checkBlock, Bool.and_eq_true] at h
      intro p hlo hhi
      by_cases he : p = start
      · subst p
        exact checkRow_sound h.1
      · simp only [List.length_cons] at hhi
        exact ih (start + 1) h.2 p (by omega) (by omega)

private theorem covered_join {n a b c : ℕ} (h1 : Covered n a b)
    (h2 : Covered n b c) : Covered n a c := by
  intro p ha hc
  by_cases hp : p < b
  · exact h1 p ha hp
  · exact h2 p (by omega) hc

private theorem block_0 : Covered 7919811902 0 64 :=
  block_sound [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 (by decide +kernel)

private theorem block_64 : Covered 7919811902 64 128 :=
  block_sound [0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] 64 (by decide +kernel)

private theorem block_128 : Covered 7919811902 128 192 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 128 (by decide +kernel)

private theorem block_192 : Covered 7919811902 192 256 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] 192 (by decide +kernel)

private theorem block_256 : Covered 7919811902 256 320 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0] 256 (by decide +kernel)

private theorem block_320 : Covered 7919811902 320 384 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 13, 0, 0, 0, 3] 320 (by decide +kernel)

private theorem block_384 : Covered 7919811902 384 448 :=
  block_sound [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 3, 0, 0, 0, 0] 384 (by decide +kernel)

private theorem block_448 : Covered 7919811902 448 512 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0] 448 (by decide +kernel)

private theorem block_512 : Covered 7919811902 512 576 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 512 (by decide +kernel)

private theorem block_576 : Covered 7919811902 576 640 :=
  block_sound [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 109, 0, 0, 0, 0, 0, 0, 0, 0] 576 (by decide +kernel)

private theorem block_640 : Covered 7919811902 640 704 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0] 640 (by decide +kernel)

private theorem block_704 : Covered 7919811902 704 768 :=
  block_sound [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 4651, 0, 0, 0, 0, 0, 11, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 704 (by decide +kernel)

private theorem block_768 : Covered 7919811902 768 832 :=
  block_sound [0, 13, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 768 (by decide +kernel)

private theorem block_832 : Covered 7919811902 832 896 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 832 (by decide +kernel)

private theorem block_896 : Covered 7919811902 896 960 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 896 (by decide +kernel)

private theorem block_960 : Covered 7919811902 960 1024 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 960 (by decide +kernel)

private theorem block_1024 : Covered 7919811902 1024 1088 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] 1024 (by decide +kernel)

private theorem block_1088 : Covered 7919811902 1088 1152 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 59, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1088 (by decide +kernel)

private theorem block_1152 : Covered 7919811902 1152 1216 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] 1152 (by decide +kernel)

private theorem block_1216 : Covered 7919811902 1216 1280 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1216 (by decide +kernel)

private theorem block_1280 : Covered 7919811902 1280 1344 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1280 (by decide +kernel)

private theorem block_1344 : Covered 7919811902 1344 1408 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0] 1344 (by decide +kernel)

private theorem block_1408 : Covered 7919811902 1408 1472 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 523, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13] 1408 (by decide +kernel)

private theorem block_1472 : Covered 7919811902 1472 1536 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0] 1472 (by decide +kernel)

private theorem block_1536 : Covered 7919811902 1536 1600 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 22307, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 6047, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0] 1536 (by decide +kernel)

private theorem block_1600 : Covered 7919811902 1600 1664 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11] 1600 (by decide +kernel)

private theorem block_1664 : Covered 7919811902 1664 1728 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1823, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1664 (by decide +kernel)

private theorem block_1728 : Covered 7919811902 1728 1792 :=
  block_sound [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 821, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 617, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0] 1728 (by decide +kernel)

private theorem block_1792 : Covered 7919811902 1792 1856 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 1792 (by decide +kernel)

private theorem block_1856 : Covered 7919811902 1856 1920 :=
  block_sound [0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 1856 (by decide +kernel)

private theorem block_1920 : Covered 7919811902 1920 1984 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] 1920 (by decide +kernel)

private theorem block_1984 : Covered 7919811902 1984 2048 :=
  block_sound [0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 1984 (by decide +kernel)

private theorem block_2048 : Covered 7919811902 2048 2112 :=
  block_sound [0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2048 (by decide +kernel)

private theorem block_2112 : Covered 7919811902 2112 2176 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 487, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2112 (by decide +kernel)

private theorem block_2176 : Covered 7919811902 2176 2240 :=
  block_sound [0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1277, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2176 (by decide +kernel)

private theorem block_2240 : Covered 7919811902 2240 2304 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1237, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 359, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 2240 (by decide +kernel)

private theorem block_2304 : Covered 7919811902 2304 2368 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2304 (by decide +kernel)

private theorem block_2368 : Covered 7919811902 2368 2432 :=
  block_sound [0, 0, 0, 43, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 2368 (by decide +kernel)

private theorem block_2432 : Covered 7919811902 2432 2496 :=
  block_sound [0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2432 (by decide +kernel)

private theorem block_2496 : Covered 7919811902 2496 2560 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 571, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0] 2496 (by decide +kernel)

private theorem block_2560 : Covered 7919811902 2560 2624 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0] 2560 (by decide +kernel)

private theorem block_2624 : Covered 7919811902 2624 2688 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1831, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0] 2624 (by decide +kernel)

private theorem block_2688 : Covered 7919811902 2688 2752 :=
  block_sound [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0] 2688 (by decide +kernel)

private theorem block_2752 : Covered 7919811902 2752 2816 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2752 (by decide +kernel)

private theorem block_2816 : Covered 7919811902 2816 2880 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 149, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] 2816 (by decide +kernel)

private theorem block_2880 : Covered 7919811902 2880 2944 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] 2880 (by decide +kernel)

private theorem block_2944 : Covered 7919811902 2944 3008 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 2944 (by decide +kernel)

private theorem block_3008 : Covered 7919811902 3008 3072 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] 3008 (by decide +kernel)

private theorem block_3072 : Covered 7919811902 3072 3136 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 541, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3072 (by decide +kernel)

private theorem block_3136 : Covered 7919811902 3136 3200 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 113, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 3136 (by decide +kernel)

private theorem block_3200 : Covered 7919811902 3200 3264 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3200 (by decide +kernel)

private theorem block_3264 : Covered 7919811902 3264 3328 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 41, 0, 0, 0, 3, 0, 0, 0, 0] 3264 (by decide +kernel)

private theorem block_3328 : Covered 7919811902 3328 3392 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3328 (by decide +kernel)

private theorem block_3392 : Covered 7919811902 3392 3456 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33161, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 3392 (by decide +kernel)

private theorem block_3456 : Covered 7919811902 3456 3520 :=
  block_sound [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 5, 0, 0] 3456 (by decide +kernel)

private theorem block_3520 : Covered 7919811902 3520 3584 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3520 (by decide +kernel)

private theorem block_3584 : Covered 7919811902 3584 3648 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 1693, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 251, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0] 3584 (by decide +kernel)

private theorem block_3648 : Covered 7919811902 3648 3712 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0] 3648 (by decide +kernel)

private theorem block_3712 : Covered 7919811902 3712 3776 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3712 (by decide +kernel)

private theorem block_3776 : Covered 7919811902 3776 3840 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 3776 (by decide +kernel)

private theorem block_3840 : Covered 7919811902 3840 3904 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3840 (by decide +kernel)

private theorem block_3904 : Covered 7919811902 3904 3968 :=
  block_sound [0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] 3904 (by decide +kernel)

private theorem block_3968 : Covered 7919811902 3968 4032 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] 3968 (by decide +kernel)

private theorem block_4032 : Covered 7919811902 4032 4096 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4032 (by decide +kernel)

private theorem block_4096 : Covered 7919811902 4096 4160 :=
  block_sound [0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] 4096 (by decide +kernel)

private theorem block_4160 : Covered 7919811902 4160 4224 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4160 (by decide +kernel)

private theorem block_4224 : Covered 7919811902 4224 4288 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] 4224 (by decide +kernel)

private theorem block_4288 : Covered 7919811902 4288 4352 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0] 4288 (by decide +kernel)

private theorem block_4352 : Covered 7919811902 4352 4416 :=
  block_sound [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 4352 (by decide +kernel)

private theorem block_4416 : Covered 7919811902 4416 4480 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4416 (by decide +kernel)

private theorem block_4480 : Covered 7919811902 4480 4544 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 4480 (by decide +kernel)

private theorem block_4544 : Covered 7919811902 4544 4608 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 859, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 103, 0, 0, 0, 0] 4544 (by decide +kernel)

private theorem block_4608 : Covered 7919811902 4608 4672 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0] 4608 (by decide +kernel)

private theorem block_4672 : Covered 7919811902 4672 4736 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1279, 0, 0, 0, 3, 0, 0] 4672 (by decide +kernel)

private theorem block_4736 : Covered 7919811902 4736 4800 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 4736 (by decide +kernel)

private theorem block_4800 : Covered 7919811902 4800 4864 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5167, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] 4800 (by decide +kernel)

private theorem block_4864 : Covered 7919811902 4864 4928 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 4864 (by decide +kernel)

private theorem block_4928 : Covered 7919811902 4928 4992 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0] 4928 (by decide +kernel)

private theorem block_4992 : Covered 7919811902 4992 5056 :=
  block_sound [0, 7, 0, 0, 0, 0, 0, 51839, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] 4992 (by decide +kernel)

private theorem block_5056 : Covered 7919811902 5056 5120 :=
  block_sound [0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 283, 0, 0, 0, 0, 0, 7] 5056 (by decide +kernel)

private theorem block_5120 : Covered 7919811902 5120 5184 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] 5120 (by decide +kernel)

private theorem block_5184 : Covered 7919811902 5184 5248 :=
  block_sound [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5184 (by decide +kernel)

private theorem block_5248 : Covered 7919811902 5248 5312 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0] 5248 (by decide +kernel)

private theorem block_5312 : Covered 7919811902 5312 5376 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 263, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5312 (by decide +kernel)

private theorem block_5376 : Covered 7919811902 5376 5440 :=
  block_sound [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 5, 0, 0] 5376 (by decide +kernel)

private theorem block_5440 : Covered 7919811902 5440 5504 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5440 (by decide +kernel)

private theorem block_5504 : Covered 7919811902 5504 5568 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 2729, 0, 0, 0, 0] 5504 (by decide +kernel)

private theorem block_5568 : Covered 7919811902 5568 5632 :=
  block_sound [0, 337, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0] 5568 (by decide +kernel)

private theorem block_5632 : Covered 7919811902 5632 5696 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 11, 0, 0, 0, 3, 0, 0] 5632 (by decide +kernel)

private theorem block_5696 : Covered 7919811902 5696 5760 :=
  block_sound [0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5696 (by decide +kernel)

private theorem block_5760 : Covered 7919811902 5760 5824 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0] 5760 (by decide +kernel)

private theorem block_5824 : Covered 7919811902 5824 5888 :=
  block_sound [0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5824 (by decide +kernel)

private theorem block_5888 : Covered 7919811902 5888 5952 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 5888 (by decide +kernel)

private theorem block_5952 : Covered 7919811902 5952 6016 :=
  block_sound [0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0] 5952 (by decide +kernel)

private theorem block_6016 : Covered 7919811902 6016 6080 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 59] 6016 (by decide +kernel)

private theorem block_6080 : Covered 7919811902 6080 6144 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 199, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] 6080 (by decide +kernel)

private theorem block_6144 : Covered 7919811902 6144 6208 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0] 6144 (by decide +kernel)

private theorem block_6208 : Covered 7919811902 6208 6272 :=
  block_sound [0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0] 6208 (by decide +kernel)

private theorem block_6272 : Covered 7919811902 6272 6336 :=
  block_sound [0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 6272 (by decide +kernel)

private theorem block_6336 : Covered 7919811902 6336 6400 :=
  block_sound [0, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 53, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0] 6336 (by decide +kernel)

private theorem block_6400 : Covered 7919811902 6400 6464 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6400 (by decide +kernel)

private theorem block_6464 : Covered 7919811902 6464 6528 :=
  block_sound [0, 0, 0, 0, 0, 389, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] 6464 (by decide +kernel)

private theorem block_6528 : Covered 7919811902 6528 6592 :=
  block_sound [0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6528 (by decide +kernel)

private theorem block_6592 : Covered 7919811902 6592 6656 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0] 6592 (by decide +kernel)

private theorem block_6656 : Covered 7919811902 6656 6720 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3] 6656 (by decide +kernel)

private theorem block_6720 : Covered 7919811902 6720 6784 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6720 (by decide +kernel)

private theorem block_6784 : Covered 7919811902 6784 6848 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0] 6784 (by decide +kernel)

private theorem block_6848 : Covered 7919811902 6848 6912 :=
  block_sound [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3] 6848 (by decide +kernel)

private theorem block_6912 : Covered 7919811902 6912 6976 :=
  block_sound [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0] 6912 (by decide +kernel)

private theorem block_6976 : Covered 7919811902 6976 7040 :=
  block_sound [0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 613, 0, 0, 0, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1031] 6976 (by decide +kernel)

private theorem block_7040 : Covered 7919811902 7040 7069 :=
  block_sound [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 7040 (by decide +kernel)

private theorem all_smaller : Covered 7919811902 0 7069 :=
  (covered_join (covered_join (covered_join (covered_join (covered_join (covered_join block_0 (covered_join block_64 block_128)) (covered_join block_192 (covered_join block_256 block_320))) (covered_join (covered_join block_384 (covered_join block_448 block_512)) (covered_join (covered_join block_576 block_640) (covered_join block_704 block_768)))) (covered_join (covered_join (covered_join block_832 (covered_join block_896 block_960)) (covered_join (covered_join block_1024 block_1088) (covered_join block_1152 block_1216))) (covered_join (covered_join block_1280 (covered_join block_1344 block_1408)) (covered_join (covered_join block_1472 block_1536) (covered_join block_1600 block_1664))))) (covered_join (covered_join (covered_join (covered_join block_1728 (covered_join block_1792 block_1856)) (covered_join (covered_join block_1920 block_1984) (covered_join block_2048 block_2112))) (covered_join (covered_join block_2176 (covered_join block_2240 block_2304)) (covered_join (covered_join block_2368 block_2432) (covered_join block_2496 block_2560)))) (covered_join (covered_join (covered_join block_2624 (covered_join block_2688 block_2752)) (covered_join (covered_join block_2816 block_2880) (covered_join block_2944 block_3008))) (covered_join (covered_join block_3072 (covered_join block_3136 block_3200)) (covered_join (covered_join block_3264 block_3328) (covered_join block_3392 block_3456)))))) (covered_join (covered_join (covered_join (covered_join (covered_join block_3520 (covered_join block_3584 block_3648)) (covered_join (covered_join block_3712 block_3776) (covered_join block_3840 block_3904))) (covered_join (covered_join block_3968 (covered_join block_4032 block_4096)) (covered_join (covered_join block_4160 block_4224) (covered_join block_4288 block_4352)))) (covered_join (covered_join (covered_join block_4416 (covered_join block_4480 block_4544)) (covered_join (covered_join block_4608 block_4672) (covered_join block_4736 block_4800))) (covered_join (covered_join block_4864 (covered_join block_4928 block_4992)) (covered_join (covered_join block_5056 block_5120) (covered_join block_5184 block_5248))))) (covered_join (covered_join (covered_join (covered_join block_5312 (covered_join block_5376 block_5440)) (covered_join (covered_join block_5504 block_5568) (covered_join block_5632 block_5696))) (covered_join (covered_join block_5760 (covered_join block_5824 block_5888)) (covered_join (covered_join block_5952 block_6016) (covered_join block_6080 block_6144)))) (covered_join (covered_join (covered_join block_6208 (covered_join block_6272 block_6336)) (covered_join (covered_join block_6400 block_6464) (covered_join block_6528 block_6592))) (covered_join (covered_join block_6656 (covered_join block_6720 block_6784)) (covered_join (covered_join block_6848 block_6912) (covered_join block_6976 block_7040)))))))

theorem least_isolated_summand :
    IsLeast {p : ℕ | ∃ q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = 7919811902} 7069 := by
  constructor
  · refine ⟨7919804833, ⟨prime_7069, ?_, ?_⟩, ⟨prime_7919804833, ?_, ?_⟩, by decide⟩
    · exact composite_sound (p := 7067) (d := 37) (by decide +kernel)
    · exact composite_sound (p := 7071) (d := 3) (by decide +kernel)
    · exact composite_sound (p := 7919804831) (d := 571) (by decide +kernel)
    · exact composite_sound (p := 7919804835) (d := 3) (by decide +kernel)
  · intro p hp
    change (∃ q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = 7919811902) at hp
    by_contra! h
    obtain ⟨q, hp, hq, hsum⟩ := hp
    have heq : q = 7919811902 - p := by omega
    subst q
    exact all_smaller p (Nat.zero_le p) h ⟨hp, hq⟩

end A398551
