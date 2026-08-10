/-
  GammaTower.EtaClass — the eta class at the base of the tower:
  K_1 = F2 s + F2 t with the unipotent P-action (s,t) -> (s+t, t) and
  trivial sigma-action. The connecting cocycle of the H^1 generator is

      E(g,h) = s   if g, h in {sigma, sigmaP},   0 otherwise,

  and we certify: E is a 2-cocycle, E is not a coboundary (all 256
  1-cochains exhausted), hence eta = [E] != 0 in H^2(V4; K_1).

  Core Lean 4 only.
-/

namespace GammaTower

/-- V4, encoded by (P-part, sigma-part). -/
abbrev G := Bool × Bool

def gmul (g h : G) : G := (xor g.1 h.1, xor g.2 h.2)

/-- K_1: coefficient pairs (s-coordinate, t-coordinate) over F2. -/
abbrev K := Bool × Bool

def kadd (x y : K) : K := (xor x.1 y.1, xor x.2 y.2)

/-- The action: P (and sigmaP) act by the unipotent matrix (s,t)->(s+t,t)
    — wait: the matrix [[1,1],[0,1]] sends the basis vector t to s + t and
    fixes s; on coordinates (a_s, a_t) it gives (a_s + a_t, a_t).
    sigma acts trivially. -/
def act (g : G) (x : K) : K :=
  if g.1 then (xor x.1 x.2, x.2) else x

/-- The eta cocycle: value s on the four sigma-pairs. -/
def E (g h : G) : K :=
  if !g.1 && g.2 && !h.1 && h.2 || !g.1 && g.2 && h.1 && h.2
     || g.1 && g.2 && !h.1 && h.2 || g.1 && g.2 && h.1 && h.2 then
    (true, false)
  else (false, false)

instance decForallP {p : Bool × Bool → Prop} [DecidablePred p] :
    Decidable (∀ x : Bool × Bool, p x) :=
  decidable_of_iff
      (p (false, false) ∧ p (false, true) ∧ p (true, false) ∧ p (true, true))
    ⟨fun ⟨h1, h2, h3, h4⟩ x =>
       match x with
       | (false, false) => h1
       | (false, true)  => h2
       | (true, false)  => h3
       | (true, true)   => h4,
     fun h => ⟨h _, h _, h _, h _⟩⟩

instance decForallBool {p : Bool → Prop} [DecidablePred p] :
    Decidable (∀ b : Bool, p b) :=
  decidable_of_iff (p false ∧ p true)
    ⟨fun ⟨h0, h1⟩ b => by cases b <;> assumption,
     fun h => ⟨h false, h true⟩⟩

/-- The action is by commuting involutions compatible with the group. -/
theorem act_mul : ∀ (g h : G) (x : K), act (gmul g h) x = act g (act h x) := by
  decide

/-- E is supported exactly on the sigma-pairs, with value the socle
    generator s. -/
theorem E_support :
    E (false, true) (false, true) = (true, false) ∧
    E (false, true) (true, true) = (true, false) ∧
    E (true, true) (false, true) = (true, false) ∧
    E (true, true) (true, true) = (true, false) ∧
    E (true, false) (true, false) = (false, false) ∧
    E (false, false) (false, true) = (false, false) := by
  decide

/-- E is a 2-cocycle: g·E(h,k) + E(gh,k) + E(g,hk) + E(g,h) = 0. -/
theorem E_cocycle :
    ∀ g h k : G,
      kadd (act g (E h k)) (kadd (E (gmul g h) k) (kadd (E g (gmul h k)) (E g h)))
        = (false, false) := by
  decide

/-- E is not a coboundary: for every 1-cochain c : G -> K_1 (all 256,
    encoded by its four values), the coboundary
    (dc)(g,h) = g·c(h) + c(gh) + c(g) differs from E somewhere.
    Hence eta = [E] is a nonzero class in H^2(V4; K_1). -/
theorem E_not_coboundary :
    ∀ c1 cP cS cSP : K,
      ¬ (∀ g h : G,
          (let c : G → K := fun x =>
            match x with
            | (false, false) => c1
            | (true, false)  => cP
            | (false, true)  => cS
            | (true, true)   => cSP
          kadd (act g (c h)) (kadd (c (gmul g h)) (c g))) = E g h) := by
  decide

end GammaTower
