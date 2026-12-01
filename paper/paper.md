# The Carrier's Internal 2-Adic Tower Is Split-Positive: Levelwise Obstruction Values Without a Persistent Class

**Won Chul Yang** (independent researcher) — wcy0969@gmail.com

**Public edition v1.0 (2026).**

---

## Abstract

The dual-rail carrier D4 carries a degree-one, 2-primary obstruction — the carry, realized as the socle differential of its resolved block W₂ over R = 𝔽₂[V₄] [8]. This paper asks whether the carry seeds a carrier-*internal* 2-adic tower: a level-indexed family of coefficient objects whose connecting obstructions repeat the seed at every level m. The answer is a precise **split**. First, a **route-forcing theorem**: over R ≅ 𝔽₂[u,v]/(u²,v²) the radical cubes to zero, so no ordinary module supports a Loewy tower of depth beyond three — and we prove the stronger statement that **no uniserial R-module of Loewy length three exists at all** (commutativity of u and v forces the second step to die), so the module-theoretic route out of the seed is closed already at the first climb; only *coefficient-system* towers, which are not R-modules, survive. Second, on the surviving route, the signed-unipotent family K_m = (ℤ/2^m)² (rail swap acting by [[1,1],[0,−1]], De Morgan involution trivially — the family published in [9]) is analyzed **for all m** by a closed-form crossed-homomorphism computation: H¹(V₄; K_m) = C₂ with explicit generator e_m, the connecting map of the socle sequence 0 → K₁ → K_{m+1} → K_m → 0 sends e_m to a fixed nonzero class η ∈ H²(V₄; K₁) (dim H² = 1) at every level, and the reduction H¹(K_{m+1}) → H¹(K_m) annihilates the generator. Third, the **split-positive theorem**: a levelwise obstruction *value* (η, the same class at every rung) exists for all m, while a reduction-persistent nonzero *class* is impossible — by exactness, the image of the reduction equals the kernel of the connecting map, which is zero. The tower is genuinely there, and genuinely refuses to be a single persistent object: the level index is irreducible data, and the correct encoding is the level-indexed family (m, K_m, H¹, δ_m, η). We identify η by an explicit convention-independent cocycle (supported on the four σ-pairs with socle value) and untangle a notational trap about its monomial labels. No identification with quantum-code Bockstein towers is claimed — the scoped no-go separating the two is published [9]; this tower is the carrier-internal object that survives on the carrier's own side of that separation. All finite identities and the all-m arithmetic are machine-verified in Lean 4 (core only) and independently replayed.

---

## 1. Introduction

The published core of this series established: the dual-rail carrier's single essential cohomological obstruction is degree-one and 2-primary — the carry, the resolved-face character of the Klein four-group V₄, realized intrinsically as the nonsplit socle extension of the resolved block W₂ over R = 𝔽₂[V₄] [8]; the carry decouples from every degree-three object by bidegree [8]; the negation-cost filtration is a *level*, not a degree [6, 7]; and the carrier's candidate coefficient towers were computed in the course of separating the carry from the Bockstein obstructions of quantum CSS codes: the native tower stops at m = 1, the sign-twisted tower has all rungs but zero persistent obstruction, and a third, signed-unipotent family K_m = (ℤ/2^m)² has one-dimensional H¹ with nonzero connecting map at every computed level [9].

This paper is about that third family — the carrier-*internal* 2-adic tower — and it answers three questions completely, on the four-element carrier:

1. **Why a coefficient tower?** (§3) Could an ordinary R-module tower extend the socle seed instead — a module W_m whose Loewy ladder climbs with m? No: rad(R)³ = 0 caps every module's Loewy length at three, and — stronger — **no uniserial R-module of Loewy length three exists** (Theorem 3.2; the commutativity relation uv = vu kills the second step). The seed W₂ is uniserial of length two; it cannot be climbed even once within R-modules. The route through ℤ/2^m coefficient systems — which are not R-modules — is the only survivor. This forcing argument is the paper's structural foundation and appears here in full for the first time.
2. **What does the surviving tower do, for all m?** (§4) A closed-form crossed-homomorphism computation, uniform in m: H¹(V₄; K_m) = C₂, generator e_m (value 2^{m−1}·s on the De Morgan involution), connecting class δ_m(e_m) = η ≠ 0 fixed for all m, reduction annihilating the generator. The m ≤ 6 enumerations published in [9] are the finite shadow of this theorem.
3. **What is the tower's verdict?** (§5–§6) **Split-positive**: the levelwise obstruction value exists at every rung, and a reduction-persistent class is impossible — not by accident but by exactness. The tower is real; it just cannot be compressed into one class. The correct object is the level-indexed family, with the level as irreducible data (§6), in exact parallel with the level ≠ degree principle across the series.

**What is not claimed.** No identification of this tower with quantum-code Bockstein towers — the published scoped no-go [9] separates them, and nothing here crosses it; this tower is what lives on the carrier's own side. No claim beyond the four-element carrier. No Lean formalization of the H² dimension count (it is replay-verified; the Lean layer covers the cocycle identities, the non-coboundary exhaustion, the ladder counts, and the all-m arithmetic core).

---

## 2. The seed

**Definition 2.1.** D4 is the dual-rail carrier — the four-element De Morgan lattice of Belnap's logic [1, 2]: states UNK, TRU, FAL, CON with componentwise lattice structure; V₄ = ⟨σ, P⟩ its symmetry group (σ the De Morgan involution, P the monotone rail swap, σP fixing the resolved face pointwise). R = 𝔽₂[V₄] ≅ 𝔽₂[u,v]/(u², v²) with u = P − 1, v = σP − 1: a four-dimensional commutative local ring with maximal ideal m = (u, v) and m³ = 0 ([8, Lemma 2.2]).

**The seed (published).** The resolved block W₂ = 𝔽₂{TRU, FAL} has one-dimensional socle ⟨TRU + FAL⟩; its socle sequence is nonsplit; the connecting differential δ(TRU) = u·TRU = TRU + FAL realizes the carry class in Ext¹_R(k, k) = H¹(V₄;𝔽₂) [8, Thm. 4.2]. In tower coordinates we write s for the socle generator (the image of TRU + FAL) and t for the head lift (the image of TRU); at the base, the P-action on 𝔽₂s ⊕ 𝔽₂t is unipotent — (P−1)t = s, (P−1)s = 0 — and σP acts the same way while σ acts trivially in the presentation used throughout ([9, §8]; the replayed family).

**The question.** Does the seed extend to a *tower*: for each level m, an object K_m with a distinguished cohomology class whose connecting obstruction reproduces the seed — so that the carrier owns an internal 2-adic ladder in the way its quantum-code sibling owns the Bockstein ladder [3, 9]?

---

## 3. Route forcing: modules cannot climb

Two candidate routes present themselves: (i) an *R-module* route — find modules W_m whose Loewy ladders deepen with m, extending W₂; (ii) a *coefficient-system* route — keep the group V₄ and change the coefficients to ℤ/2^m with a chosen action. This section closes route (i) completely.

**Proposition 3.1 (the radical cap).** rad(R)³ = 0. Hence every R-module has Loewy length at most 3: no R-module realizes a Loewy ladder of depth m ≥ 4.

*Proof.* rad(R) = m = (u,v) with u² = v² = 0 and uv = vu, so m² = ⟨uv⟩ and m³ = ⟨u²v, uv²⟩ = 0. The Loewy length of any module is bounded by the nilpotency degree of the radical [10, 11]. ∎

The cap still permits depth 3. The stronger obstruction is:

**Theorem 3.2 (no uniserial length-3 module).** There is no uniserial R-module of Loewy length 3 — with *any* composition factors.

*Proof.* Suppose M is uniserial of Loewy length 3 with top generator x, so rad M = mM, rad²M = m²M = ⟨uvx⟩ ≠ 0, rad³M = 0, and dim (rad M / rad²M) = 1. The layer rad M/rad²M is spanned by the images of ux and vx, so some nonzero 𝔽₂-combination lies in rad²M. Two cases (the third, vx + rad² spanning with ux ∈ rad², is symmetric to the first under u ↔ v):

*Case ux ∈ rad²M.* Then rad²M = m·rad M = m(⟨vx⟩ + rad²M) = ⟨uvx, v²x⟩ + m·rad²M = ⟨uvx⟩ (v² = 0, m·rad² ⊆ rad³ = 0). Write ux = c·uvx with c ∈ 𝔽₂. Apply v: uvx = v(ux) = c·uv²x = 0 (using vu = uv and v² = 0). So rad²M = ⟨uvx⟩ = 0 — contradicting Loewy length 3.

*Case ux + vx ∈ rad²M.* Then rad M = ⟨ux⟩ + rad²M, so rad²M = m·rad M = ⟨u·ux, v·ux⟩ + 0 = ⟨uvx⟩ (u² = 0). Write ux + vx = c·uvx. Apply u: u²x + uvx = c·u²vx, i.e. uvx = 0 — the same contradiction. ∎

**Corollary 3.3 (route forcing).** The socle seed W₂ — uniserial of Loewy length 2 — admits no uniserial R-module extension of length 3: the module route out of the seed is closed at the very first climb, and (Proposition 3.1) closed absolutely from depth 4. Any carrier-internal tower must therefore live on route (ii): ℤ/2^m coefficient systems for V₄, which are not R-modules and hence evade both obstructions. ∎

**Remark 3.4.** R = 𝔽₂[V₄] is of tame representation type with a classified module category [10, 12]; Theorem 3.2 is consistent with (and independently checkable against) that classification, but the direct proof above needs none of it. Note also that the regular module offers no detour: R/soc(R) has radical layer of dimension 2 — a two-leg diamond, not a chain.

---

## 4. The tower, for all m

**Definition 4.1 (the signed-unipotent family; published object [9]).** For m ≥ 1 let K_m = (ℤ/2^m)s ⊕ (ℤ/2^m)t with V₄-action: P and σP act by M = [[1, 1], [0, −1]] (mod 2^m), σ acts trivially. M² = I, and at m = 1 the action reduces to the unipotent seed action of §2. The socle sequences 0 → K₁ →^{×2^m} K_{m+1} → K_m → 0 (the kernel is the 2^m-multiples, a copy of K₁ with the base action) connect the levels.

Cohomology conventions: inhomogeneous cochains, crossed homomorphisms Z¹, coboundaries B¹ [4, 5].

**Theorem 4.2 (the ladder, closed form, all m ≥ 1).** Write a = f(P), b = f(σ) for a normalized crossed homomorphism f : V₄ → K_m; then f(σP) = a + M·b is determined, and:

1. **Cocycles.** The conditions are (I + M)a = 0, 2b = 0, (M − I)b = 0; in coordinates: a = (a₁, −2a₁) with a₁ free, and b = (ε·2^{m−1}, 0) with ε ∈ {0, 1}. Hence |Z¹| = 2^{m+1}.
2. **Coboundaries.** B¹ = {a = (c, −2c), b = 0 : c ∈ ℤ/2^m}: exactly the a-leg. Hence |B¹| = 2^m.
3. **Cohomology.** H¹(V₄; K_m) = C₂, generated by e_m: a = 0, b = (2^{m−1}, 0) — value 2^{m−1}·s on the De Morgan involution.
4. **Connecting map.** Lifting e_m to the level-(m+1) cochain by the same formula, the cocycle defect is (dE_m)(g, h) = 2^m·s whenever g, h ∈ {σ, σP} and 0 otherwise; dividing by the socle injection ×2^m gives the K₁-valued 2-cocycle E supported on the four σ-pairs with value s. Thus δ_m(e_m) = [E] =: η, **the same class for every m**, and η ≠ 0 (Theorem 5.1); in particular ker δ_m = 0.
5. **Reduction.** The coefficient reduction K_{m+1} → K_m sends e_{m+1} (value 2^m·s) to 0. Hence the image of H¹(K_{m+1}) → H¹(K_m) is zero.

*Proof.* (1) The relations of V₄ give: f(P²) = f(1) = 0 ⟺ a + M·a = (I+M)a = 0; I + M = [[2,1],[0,0]], so the condition is 2a₁ + a₂ = 0, i.e. a₂ = −2a₁ with a₁ free. f(σ²) = 0 ⟺ 2b = 0 (σ acts trivially), so both coordinates of b are order-2 residues, i.e. lie in {0, 2^{m−1}}. Commutation Pσ = σP ⟺ a + M·b = b + a ⟺ (M − I)b = 0; M − I = [[0,1],[0,−2]] forces b₂ = 0. Counting: 2^m choices for a₁ times 2 for ε. (2) A coboundary is g ↦ (g − 1)·c; for g = σ this is 0, for g = P it is (M − I)c = (c₂, −2c₂) — as c₂ ranges over ℤ/2^m this is exactly the a-leg, injectively. (3) |Z¹|/|B¹| = 2; the displayed e_m is a cocycle (ε = 1) not of coboundary shape (its b-part is nonzero). (4) Lift e_m by the same formula into K_{m+1}; the only relation that fails is 2b = 0: now 2b = (2^m, 0) = 2^m·s ≠ 0 in ℤ/2^{m+1}. The defect (dE)(g,h) = E(g) + g·E(h) − E(gh) is therefore nonzero exactly where the σ²-type relation is invoked — the pairs with g, h ∈ {σ, σP} — with constant value 2^m·s (a finite check over the sixteen pairs, kernel-verified and replayed for m = 1..8). Dividing by ×2^m yields E. (5) e_{m+1} has value 2^m·s, and 2^m ≡ 0 (mod 2^m). ∎

**Remark 4.3.** The m ≤ 6 tables of [9] (|Z¹| = 2^{m+1}, |B¹| = 2^m, |H¹| = 2, δ nonzero, ker δ = 0, image of reduction zero) are the enumerated shadow of Theorem 4.2; the shipped replay re-verifies the closed forms against full enumeration for m ≤ 5 and the parametrization for m ≤ 8.

---

## 5. The η class

**Theorem 5.1.** Let K₁ = 𝔽₂s ⊕ 𝔽₂t with the base action (§2), and let E : V₄² → K₁ be the cocycle supported on the four pairs (g,h) with g, h ∈ {σ, σP}, with constant value s. Then E is a 2-cocycle, E is not a coboundary (all 256 1-cochains exhausted, kernel-checked), and dim H²(V₄; K₁) = 1 — replay-verified in the full inhomogeneous bar complex (dim Z² = 7, dim B² = 6) *and* reconciled with the normalized complex (dim Z² = 5, dim B² = 4): the degenerate subcomplex is acyclic and shifts both by 2, leaving H² = 1 either way, with the offset itself machine-checked. Hence

> η = [E] ≠ 0 is *the* nonzero class of H²(V₄; K₁),

and Theorem 4.2(4) reads: **the tower's connecting obstruction is η at every level.**

*Proof.* The cocycle identity and the coboundary exhaustion are finite computations (kernel-checked; §9). The dimension count is an exact 𝔽₂ rank computation (replayed; two independent implementations agree). Nonvanishing follows from the exhaustion; uniqueness from the dimension. ∎

**Remark 5.2 (monomial labels: a notational trap).** It is tempting to label η by monomials in the degree-one generators x_P, x_σ of H\*(V₄;𝔽₂) via the socle embedding s ⊗ (−) : H²(V₄;𝔽₂) → H²(V₄;K₁). Care: this embedding is *not* injective on classes — its effect depends on the extension convention used to present K₁. In the presentation of Definition 4.1 (extension along the P-direction), one finds [s ⊗ x_P²] = [s ⊗ x_P x_σ] = 0 while [s ⊗ x_σ²] = η — consistent with E's support on the σ-pairs. In the *diagonal* presentation (extension along x_P + x_σ) all three monomial classes equal η, and there the diagonal square [s ⊗ (x_P + x_σ)²] = [s ⊗ (x_P² + x_σ²)] = η + η = 0 — a genuine trap: the naive "square of the extension class" vanishes even though η does not. A convention-independent description is the explicit cocycle E of Theorem 5.1 (which is what the Lean layer certifies), or the all-monomials representative s ⊗ (x_P² + x_P x_σ + x_σ²), which lands on η in both presentations. The shipped replay computes all three monomial classes in both conventions and certifies this remark.

---

## 6. The split-positive theorem

**Theorem 6.1 (split-positive).** For the tower (K_m)_m:

1. **(Value, every level.)** For every m ≥ 1 the levelwise obstruction value exists and is the same nonzero class: δ_m(e_m) = η ≠ 0 (Theorems 4.2, 5.1).
2. **(No persistent class.)** No nonzero reduction-persistent class exists: the image of H¹(K_{m+1}) → H¹(K_m) equals ker δ_m = 0 — directly by Theorem 4.2(4,5), and structurally by exactness of the long exact sequence (a persistent class lies in the image of the reduction, which equals the kernel of the connecting map [4]; the general principle is the published [9, Thm. 8.2]).

The two halves are not in tension: they are the two sides of the same exactness. A tower whose every rung genuinely obstructs (δ injective on H¹) is *exactly* a tower in which nothing persists. ∎

**Definition 6.2 (the level-indexed encoding).** The correct object carrying the tower's information is the **level-indexed family**

> m ↦ (m, K_m, H¹(V₄;K_m), δ_m, η),

with the level m as an explicit index. By the published counting and exactness theorems [9, §8], no single degree-one class and no single persistent tower class can encode the family: the level index is irreducible data. This is the carrier-internal face of the series' level ≠ degree principle: the carry stays in degree one [8], the levels stay levels [6, 7], and the tower stores its per-level values side by side rather than in one class.

**Remark 6.3 (the quantum boundary, unchanged).** The published scoped no-go [9] separates the carrier's towers from the Bockstein obstructions of CSS codes under six admissibility axioms; the present tower does not alter that boundary — it is precisely the object that lives on the carrier's side of it: all rungs, all values, no persistent class, while a CSS-side complex can carry nonzero Bockstein obstructions on a persistent-type class. Nothing in this paper asserts or denies any correspondence beyond what [9] proves.

---

## 7. Scope, and what is not claimed

- **D4 / V₄ only.** All computations are for the four-element carrier's symmetry group. Larger De Morgan lattices are open.
- **Uniseriality is the exact obstruction claimed.** Theorem 3.2 closes uniserial length-3 modules; R-modules with non-chain Loewy diagrams of length 3 exist (e.g. R itself) — they are not towers extending the one-leg seed, which is what the forcing argument needs.
- **The tower is not a quantum dictionary** (Remark 6.3).
- **Verification split stated plainly:** the all-m ladder and the η cocycle identities are kernel-checked in Lean; the H² dimension count and the convention analysis are exact-arithmetic replays (two independent implementations); no result rests on an unfiled artifact.

---

## 8. Mechanization and verification

**Lean (structural spine).** The Lean 4 library `GammaTower` (core only; no mathlib, no `native_decide`, no `sorry`, no `axiom` declarations; 22 theorems: 16 axiom-free, 6 with kernel axiom profile within `[propext, Quot.sound]`; no classical choice):

- `Ladder` — the all-m arithmetic core, symbolic in p = 2^{m−1}: the b-leg order-2 classification; the connecting defect 2p ≠ 0 mod 4p with socle value 1 after division; the reduction 2p ≡ 0 mod 2p; the assembled split arithmetic, uniform in m;
- `Counts` — |Z¹| = 2^{m+1}, |B¹| = 2^m, |H¹| = 2 by full enumeration for m = 1..4;
- `EtaClass` — the action axioms, E's support table, the 2-cocycle identity, and the non-coboundary exhaustion over all 256 one-cochains.

See `lean/gammatower/` and the frozen audit `axcheck.log`.

**Replay (independent).** Two standalone exact-arithmetic scripts (Python, stdlib only), frozen outputs, all checks passing:

- `replay_eta_class.py` (66 checks) — the H² computation in the full inhomogeneous bar complex (dim Z² = 7, B² = 6, H² = 1) with a machine-checked reconciliation against the normalized convention (Z² = 5, B² = 4, H² = 1); the connecting cocycle table for m = 1..6 (identical at every level; divisibility by 2^m certified entrywise); the cocycle and non-coboundary certificates, including an explicit detecting functional annihilating B² and evaluating to 1 on η; and the full two-convention monomial analysis of Remark 5.2, with both presentations computed rather than asserted.
- `replay_allm_ladder.py` (178 checks) — the closed forms of Theorem 4.2: membership of the parametrized Z¹ verified on all sixteen pairs for m = 1..8, the converse exhaustively for m ≤ 5 (joint scan of all pairs; over a million at m = 5) and over *all* maps V₄ → K_m for m ≤ 2; B¹ matched against the enumerated coboundary image; |H¹| = 2 with the coset decomposition; the defect identity (dE_m)(g,h) = 2^m·s·σ_bit(g)σ_bit(h) over all pairs for each m; and the split verdict (ker δ_m = im ρ_m = 0) at every rung, with an independent re-derivation of η ≠ 0.

The m ≤ 6 ladder enumeration is additionally published, with its own replay, in [9].

---

## 9. Authorship and provenance

The mathematics is the author's, developed inside the author's carrier programme. AI assistance (Anthropic Claude family) was used for the machine-verification layer — the Lean 4 development, the replay scripts, and manuscript preparation — with the Lean 4 kernel as the acceptance gate for that layer. Corrections are invited.

---

## References

[1] N. D. Belnap, *A useful four-valued logic*, in: J. M. Dunn, G. Epstein (eds.), Modern Uses of Multiple-Valued Logic, Reidel, 1977, pp. 5–37. doi:10.1007/978-94-010-1161-7_2

[2] J. A. Kalman, *Lattices with involution*, Trans. Amer. Math. Soc. 87 (1958), 485–491. doi:10.1090/S0002-9947-1958-0095135-X

[3] J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Univ. Press, 2001. (Bockstein towers.)

[4] K. S. Brown, *Cohomology of Groups*, Grad. Texts in Math. 87, Springer, 1982. doi:10.1007/978-1-4684-9327-6

[5] C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Univ. Press, 1994. doi:10.1017/CBO9781139644136

[6] W. C. Yang, *The Price of NOT on D4*, 2026. GitHub: https://github.com/ycmath/price-of-not-on-d4, doi:10.5281/zenodo.21800033

[7] W. C. Yang, *The Cohomological Price of NOT*, 2026. GitHub: https://github.com/ycmath/cohomological-price-of-not, doi:10.5281/zenodo.21774597

[8] W. C. Yang, *Carry and Associator Decouple by Bidegree: the Socle Differential of the Dual-Rail Carrier*, 2026. GitHub: https://github.com/ycmath/carry-bidegree-decoupling, doi:10.5281/zenodo.21869439

[9] W. C. Yang, *The Dual-Rail Carry and the Bockstein Obstructions of CSS Codes Are Distinct Siblings: a Scoped No-Go*, 2026. GitHub: https://github.com/ycmath/carry-qec-distinct-siblings, doi:10.5281/zenodo.21869871

[10] D. J. Benson, *Representations and Cohomology I*, Cambridge Univ. Press, 1991. doi:10.1017/CBO9780511623615

[11] J. L. Alperin, *Local Representation Theory*, Cambridge Univ. Press, 1986. doi:10.1017/CBO9780511623592

[12] V. A. Bašev, *Representations of the group Z₂ × Z₂ in a field of characteristic 2*, Dokl. Akad. Nauk SSSR 141 (1961), 1015–1018.

Series hub: https://github.com/ycmath/dual-rail-carrier-program
