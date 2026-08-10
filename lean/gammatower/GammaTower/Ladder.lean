/-
  GammaTower.Ladder — the arithmetic core of the signed-unipotent ladder,
  uniform in the level m (written with p = 2^(m-1), so the modulus is 2p
  and the next level's modulus is 4p):

  * the b-leg classification: an order-2 residue is 0 or p;
  * the connecting-map defect of the H^1 generator: doubling the generator
    value p at the next level gives 2p, which is NONZERO mod 4p and maps to
    the socle generator after dividing by 2p — so delta(e_m) != 0 at every
    level;
  * the reduction kills the generator: 2p = 0 mod 2p — so the image of the
    reduction on H^1 is zero; combined with exactness (im rho = ker delta)
    this is the split: a levelwise obstruction value exists, a persistent
    class is impossible.

  Enumerated certification of the cocycle/coboundary counts for m = 1..4
  is in GammaTower.Counts; the K_1 eta layer is in GammaTower.EtaClass.

  Core Lean 4 only.
-/

namespace GammaTower

/-- For m ≥ 1, 2^m = 2 * 2^(m-1). -/
theorem pow_split (m : Nat) (h : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    rw [Nat.pow_succ, Nat.mul_comm]

/-- The b-leg classification (order-2 residues of Z/2p): b < 2p with
    2b ≡ 0 (mod 2p) is 0 or p — the two candidate generator values. -/
theorem b_leg (p b : Nat) (_hp : 0 < p) (hb : b < 2 * p)
    (h2 : (2 * b) % (2 * p) = 0) : b = 0 ∨ b = p := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
  cases k with
  | zero =>
    rw [Nat.mul_zero] at hk
    omega
  | succ k1 =>
    cases k1 with
    | zero =>
      rw [Nat.mul_one] at hk
      omega
    | succ k2 =>
      exfalso
      have hge : 2 * p * 2 ≤ 2 * p * (k2 + 1 + 1) :=
        Nat.mul_le_mul_left (2 * p) (by omega)
      omega

/-- The connecting-map defect at level m: the generator value p, lifted to
    the modulus-4p level, has doubled value 2p — which is NONZERO mod 4p.
    (This is the cocycle defect of the lifted generator on the sigma-pairs;
    dividing by 2p lands on the socle generator: the value 1.) -/
theorem defect_nonzero (p : Nat) (hp : 0 < p) : (2 * p) % (4 * p) = 2 * p ∧ 2 * p ≠ 0 := by
  constructor
  · exact Nat.mod_eq_of_lt (by omega)
  · omega

/-- Dividing the defect by the socle injection (×2p) gives exactly 1: the
    connecting cocycle takes the socle-generator value on the sigma-pairs. -/
theorem defect_value (p : Nat) (hp : 0 < p) : (2 * p) / (2 * p) = 1 :=
  Nat.div_self (by omega)

/-- The reduction to level m kills the next level's generator: the
    generator value at level m+1 is 2p ≡ 0 (mod 2p). Hence the image of
    the reduction on H^1 is zero at every rung. -/
theorem reduction_kills (p : Nat) : (2 * p) % (2 * p) = 0 :=
  Nat.mod_self _

/-- The split, assembled at the arithmetic level: at every rung the
    connecting defect is nonzero (a levelwise obstruction value exists)
    while the reduction image is zero — so by exactness of the long exact
    sequence (im rho = ker delta) no nonzero persistent class exists.
    (The exactness principle itself is the published companion's
    `persistent_zero_obstruction`; here we certify both arithmetic inputs
    uniformly in m via p = 2^(m-1).) -/
theorem split_arithmetic (m : Nat) (_hm : 1 ≤ m) :
    (2 * 2 ^ (m - 1)) % (4 * 2 ^ (m - 1)) ≠ 0 ∧
      (2 * 2 ^ (m - 1)) % (2 * 2 ^ (m - 1)) = 0 := by
  have hp : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
  refine ⟨?_, reduction_kills _⟩
  have h := defect_nonzero (2 ^ (m - 1)) hp
  omega

end GammaTower
