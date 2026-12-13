# AP in H∞ — Lean 4 proof audit

[**A cohomological obstruction to AP in H∞** (PDF)](AP_in_H%E2%88%9E.pdf)

The main result is the failure of the approximation property for bounded holomorphic functions on the unit disc. The failure of the uniform approximation property for the disc algebra follows as a corollary.

Start with [Conclusion.lean](Hardy/Conclusion.lean).

| Declaration | Statement | External inputs |
| --- | --- | ---: |
| `Hardy.unit_cycle` | A cycle at distance one from the boundaries | 14 |
| `Hardy.no_ap` | `¬ Hardy.AP Hardy.Hinf` | 15 |
| `Hardy.calkin_obstruction` | The cohomological obstruction and its operator and trace consequences | 16 |
| `Hardy.no_uap` | `¬ Hardy.UAP Hardy.DiscAlgebra` | 17 |

The proof of `no_ap` applies `lemma_one` to the cycle. AP would make the cycle a boundary, contradicting the distance estimate. The trace criterion and the two disc algebra inputs are independent of this argument.

## Axiom disclosure

Lean checks 291 theorem declarations across 54 modules relative to the standard axioms `propext`, `Classical.choice`, and `Quot.sound` and a total of 20 external inputs. None of the audited declarations depends on `sorryAx`.

[Manuscript correspondence and sources](ManuscriptCoverage.md) describes the mathematical assumptions. In particular, `liu_shen_blocks`, `finite_fejer`, and `fejer_integrals` each combine several facts and conventions. The correspondence between these inputs and the literature requires mathematical review. [KernelAudit.txt](KernelAudit.txt) records the dependencies of each declaration and SHA-256 hashes of the Lean sources and build configuration.

## Reproduce

Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From the project root, run

    lake exe cache get
    lake build
    lake env lean Audit.lean

The first command downloads precompiled dependencies. It can be skipped if they are already available. On Windows, run `.\check.ps1` to build and compare every dependency list with the recorded audit.

## AI assistance

OpenAI's ChatGPT assisted with generating and reviewing the Lean 4 formalization. Lean checked the proofs under the assumptions described above.
