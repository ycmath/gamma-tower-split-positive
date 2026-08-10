/-
  GammaTower.Counts — enumerated certification of the ladder counts for
  m = 1..4: |Z^1| = 2^(m+1), |B^1| = 2^m, |H^1| = 2.

  A normalized crossed homomorphism f : V4 -> K_m (P, sigmaP acting by
  M = [[1,1],[0,-1]] mod 2^m, sigma trivially) is determined by
  a = f(P) and b = f(sigma); the relations reduce to
    (I+M)a = 0   i.e. 2*a1 + a2 = 0  (mod 2^m),
    2b = 0  and  (M-I)b = 0   i.e. b2 = 0 and b1 in {0, 2^(m-1)}.
  Coboundaries are a = (c2, -2*c2), b = 0.

  We count pairs (a,b) in (Z/N)^2 x (Z/N)^2 directly by enumeration.

  Core Lean 4 only.
-/

namespace GammaTower

/-- Cocycle condition for (a1,a2,b1,b2) over Z/N. -/
def isCocycle (N a1 a2 b1 b2 : Nat) : Bool :=
  ((2 * a1 + a2) % N == 0) && ((2 * b1) % N == 0) && (b2 % N == 0)

/-- Number of cocycles (a,b) with all coordinates < N. -/
def z1count (N : Nat) : Nat :=
  ((List.range N).map (fun a1 =>
    ((List.range N).map (fun a2 =>
      ((List.range N).map (fun b1 =>
        ((List.range N).filter (fun b2 => isCocycle N a1 a2 b1 b2)).length)).foldl (·+·) 0)).foldl (·+·) 0)).foldl (·+·) 0

/-- Number of distinct coboundaries: pairs a = (c2, N - 2*c2 mod N), b = 0. -/
def b1count (N : Nat) : Nat :=
  (((List.range N).map (fun c2 => (c2, (2 * N - 2 * c2 % N) % N))).eraseDups).length

theorem z1_m1 : z1count 2 = 4 := by decide
theorem z1_m2 : z1count 4 = 8 := by decide
theorem z1_m3 : z1count 8 = 16 := by decide
theorem z1_m4 : z1count 16 = 32 := by decide

theorem b1_m1 : b1count 2 = 2 := by decide
theorem b1_m2 : b1count 4 = 4 := by decide
theorem b1_m3 : b1count 8 = 8 := by decide
theorem b1_m4 : b1count 16 = 16 := by decide

/-- |H^1| = |Z^1| / |B^1| = 2 at every checked level. -/
theorem h1_m1 : z1count 2 / b1count 2 = 2 := by decide
theorem h1_m2 : z1count 4 / b1count 4 = 2 := by decide
theorem h1_m3 : z1count 8 / b1count 8 = 2 := by decide
theorem h1_m4 : z1count 16 / b1count 16 = 2 := by decide

end GammaTower
