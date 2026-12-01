# The Carrier's Internal 2-Adic Tower Is Split-Positive

**Won Chul Yang** — public edition v1.0 (2026)

DOI: [10.5281/zenodo.21871946](https://doi.org/10.5281/zenodo.21871946)

Part of the [Dual-Rail Carrier Program](https://github.com/ycmath/dual-rail-carrier-program) — the series hub (map, citation DAG, DOIs, release standards).

Does the dual-rail carrier's carry — the socle differential of its
resolved block ([10.5281/zenodo.21869439](https://doi.org/10.5281/zenodo.21869439))
— seed a carrier-internal 2-adic tower? The answer is a precise **split**:

1. **Route forcing.** Over R = 𝔽₂[V₄] ≅ 𝔽₂[u,v]/(u²,v²): rad³ = 0 caps
   every module's Loewy length at three, and — stronger — **no uniserial
   R-module of Loewy length three exists at all** (commutativity uv = vu
   forces the second step to die, for any composition factors). The
   module route out of the socle seed is closed at the first climb; only
   ℤ/2^m *coefficient systems* survive.
2. **The tower, all m.** For the signed-unipotent family
   K_m = (ℤ/2^m)² (published in
   [10.5281/zenodo.21869871](https://doi.org/10.5281/zenodo.21869871)),
   a closed-form crossed-homomorphism computation, uniform in m:
   H¹(V₄;K_m) = C₂ with explicit generator; the connecting map sends the
   generator to a fixed nonzero class **η ∈ H²(V₄;K₁)** (dim H² = 1) at
   every level; the reduction annihilates the generator.
3. **Split-positive.** A levelwise obstruction *value* (η, the same
   class at every rung) exists for all m; a reduction-persistent
   nonzero *class* is impossible (im ρ = ker δ = 0, by exactness). The
   correct object is the **level-indexed family** (m, K_m, H¹, δ_m, η);
   the level index is irreducible data.

Plus: a convention-independent identification of η by its explicit
cocycle (socle value on the four σ-pairs), and the untangling of a
notational trap about its monomial labels (the "diagonal square"
vanishes only in the diagonal presentation — both presentations are
computed, not asserted, in the shipped replay).

No identification with quantum-code Bockstein towers is claimed — the
published scoped no-go (10.5281/zenodo.21869871) separates the two;
this tower is what lives on the carrier's side of that separation.

## Contents

```
paper/            the paper (md + LaTeX + PDF, complete proofs)
lean/gammatower/  Lean 4 development (core only; no mathlib):
    Ladder.lean    the all-m arithmetic core (symbolic in p = 2^(m-1)):
                   order-2 classification, connecting defect nonzero,
                   reduction kills the generator, the assembled split
    Counts.lean    |Z¹| = 2^(m+1), |B¹| = 2^m, |H¹| = 2 for m = 1..4
                   by full enumeration
    EtaClass.lean  the η cocycle: support table, 2-cocycle identity,
                   non-coboundary over all 256 one-cochains
    axcheck.log    frozen audit: 22 theorems, 16 axiom-free, 6 within
                   [propext, Quot.sound]; no classical choice
verification/     independent replays (Python, stdlib only) + frozen
                  outputs:
    replay_eta_class.py    66 checks: H² = 1 in both bar-complex
                           conventions (offset machine-checked), the
                           connecting table m = 1..6, the detecting
                           functional, the two-convention monomial
                           analysis
    replay_allm_ladder.py  178 checks: the closed forms for m = 1..8
                           (exhaustive converse for m ≤ 5), the defect
                           identity, the split at every rung
```

## Verification status

- **Lean**: core Lean 4 only (toolchain pinned v4.31.0), no
  `native_decide`, no `sorry`, no `axiom` declarations. 22 theorems:
  16 axiom-free, 6 with kernel axiom profile within
  `[propext, Quot.sound]`; no classical choice. The all-m statements
  are proved by symbolic integer arithmetic, not enumeration. See
  `lean/gammatower/axcheck.log`.
- **Replays**: 66/66 and 178/178, ALL PASS (frozen `*_RESULTS.out`);
  values agree with the programme-internal computations they reproduce,
  and the m ≤ 6 ladder is additionally published with its own replay in
  the companion (10.5281/zenodo.21869871).
- Verification split stated plainly in the paper: the ladder algebra and
  η's cocycle identities are kernel-checked; the H² dimension count is
  exact-arithmetic replay (two independent implementations, two
  complex conventions, reconciled).

To rebuild the Lean layer:

```
cd lean/gammatower
lake build
```

## Companion releases

- *Carry and Associator Decouple by Bidegree*:
  https://github.com/ycmath/carry-bidegree-decoupling
  (DOI: 10.5281/zenodo.21869439) — the socle seed.
- *Carry vs CSS Bockstein: Distinct Siblings*:
  https://github.com/ycmath/carry-qec-distinct-siblings
  (DOI: 10.5281/zenodo.21869871) — the tower object, the m ≤ 6 ladder,
  the exactness principle, the scoped no-go.
- *The Carrier R-Flip* (series capstone):
  https://github.com/ycmath/carrier-r-flip
  (DOI: 10.5281/zenodo.21870654).
- *The Price of NOT on D4*:
  https://github.com/ycmath/price-of-not-on-d4
  (DOI: 10.5281/zenodo.21800033).

## Authorship & provenance

Won Chul Yang, independent researcher. The mathematics is the author's,
developed inside the author's carrier programme. AI assistance (Anthropic
Claude family) was used for the machine-verification layer — the Lean 4
development, the replay scripts, and manuscript preparation — with the
Lean 4 kernel as the acceptance gate for that layer. Corrections are
invited.

## License

- Lean artifacts and scripts: Apache-2.0 (`LICENSE`)
- Text (paper, README): CC BY 4.0 (`LICENSE-text`)
