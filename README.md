# Verified Verkle Trees & Batched Stateless Multiproofs in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-verkle/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-verkle/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Verkle Trees* by John Kuszmaul (MIT CSAIL Technical Paper, 2019; adopted with Dankrad Feist's PCS multiproofs in Ethereum Statelessness), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Verkle Trees** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Width-`k` Depth Compression (`WidthKPCSNodeBranching.lean`)**: Proves `k^d = 2^{w · d}` when `k = 2^w`, cutting tree depth by factor `w` (`w = 8` for `k = 256` cuts 32-level binary depth to 4 levels!).
- **Cross-Level Multiproof Algebra (`MultiproofCrossLevelBatch.lean`)**: Formalizes random `r^j`-weighted quotient aggregation compressing arbitrarily many tree-node openings into a single polynomial evaluation check.
- **Eliminating the `(k - 1)` Wide-Merkle Penalty (`VerkleVsMerkleProofSize.lean`)**: Proves `(d + 1) < (k - 1) * d` for `k ≥ 4, d ≥ 1` (at `k = 256, d = 4`, `5` elements vs. `1,020` sibling hashes!).
- **Transcript-Unbound Multiproof Forgery & Repair (`VerkleSoundnessExtractor.lean`)**: Exhibits an immediate value-spoofing forgery if batching scalar `r` is sampled before committing `(y_0, …, y_{m-1})` (`y_0' := y_0 - r · δ, y_1' := y_1 + δ` cancels `(y_0' - y_0) + r(y_1' - y_1) = 0` at `X = z`!), and proves 2-challenge extraction when `r` hashes all `(C_i, z_i, y_i)`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| `k`-ary vector-commitment trie depth vs. binary Merkle tree depth and `O(1)` per-level child witness size | `arity_power_leaf_capacity`, `verkle_depth_strictly_smaller`, `concrete_ethereum_verkle_256_depth`, `per_node_commitment_count_one`, `key_index_div_mod_bijection` | [`WidthKPCSNodeBranching.lean`](VerifiedVerkle/WidthKPCSNodeBranching.lean) |
| Dankrad Feist / Verkle cross-commitment multiproof batching `m` `(C_i, z_i, y_i)` openings across all depths into `1` KZG/IPA opening | `single_quotient_at_t`, `two_opening_same_z_batch`, `finset_m_opening_eval_check`, `multiproof_constant_group_proof_overhead`, `two_challenge_t_unfolds_quotient` | [`MultiproofCrossLevelBatch.lean`](VerifiedVerkle/MultiproofCrossLevelBatch.lean) |
| Proving width-`k` Merkle trees pay `(k - 1) · d` sibling hashes whereas Verkle trees pay `d` commitments + `O(1)` aggregated proof | `verkle_beats_wide_merkle`, `verkle_beats_binary_merkle`, `wide_merkle_worse_than_binary_merkle`, `concrete_2pow32_comparison`, `batch_m_leaves_verkle_sublinear` | [`VerkleVsMerkleProofSize.lean`](VerifiedVerkle/VerkleVsMerkleProofSize.lean) |
| Unhashed `(C_i, z_i, y_i)` Fiat-Shamir malleability attack & prefix-stem truncation ambiguity, plus path-binding extraction | `unhashed_y_adaptive_multiproof_forgery`, `concrete_int_multiproof_forgery`, `fixed_y_two_challenge_r_extracts_both`, `injective_stem_marker_blocks_prefix_collision` | [`VerkleSoundnessExtractor.lean`](VerifiedVerkle/VerkleSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Multiproof Linear-Cancellation Forgery If `r` Does Not Hash Claimed Values `y_i` ([`VerkleSoundnessExtractor.lean`](VerifiedVerkle/VerkleSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In Verkle multiproofs `g(X) = ∑ r^i (f_i(X) - y_i)/(X - z_i)`, if two openings share evaluation index `z_0 = z_1 = z` and `y_i` can be chosen *after* seeing `r`, setting `y_0' = f_0(z) + r · δ` and `y_1' = f_1(z) - δ` makes `(f_0(X) - y_0') + r(f_1(X) - y_1')` vanish identically at `X = z` (divisible by `X - z`!) while lying about `y_0'` and `y_1'`!
   - **Our Solution**: We formalize this exact adaptive-`y_i` quotient forgery and prove unique binding of every `y_i = f_i(z_i)` when `(C_i, z_i, y_i)` are fixed prior to drawing `r`.
2. **Wide-Arity Merkle Blow-Up vs. Verkle Constant-Per-Node Overhead ([`VerkleVsMerkleProofSize.lean`](VerifiedVerkle/VerkleVsMerkleProofSize.lean))**:
   - **Open Problem During Verification**: Widening a standard Merkle tree from `k = 2` to `k = 256` *increases* proof size `(255 / 8 > 1)` instead of shrinking it!
   - **Our Solution**: We prove exact closed-form crossovers showing why `O(1)` vector-commitment witnesses invert the arity trade-off.

## Scope

This repository mechanizes width-`k` trie depth reduction, cross-level multiproof quotient batching, Merkle-vs-Verkle proof-size bounds, and Fiat-Shamir binding soundness of Verkle Trees.

## Axiom Audit

[`VerifiedVerkle/Audit/Axioms.lean`](VerifiedVerkle/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedVerkle/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_verkle,
  author       = {Xu, Hao},
  title        = {{Verified Verkle}: A {Lean~4} Formalization of Width-$k$ Vector-Commitment Tries, Cross-Level Batched Multiproofs, Proof-Size Compression over {Merkle} Trees, and Stem-Collision Guards},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-verkle}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Verkle Trees* by John Kuszmaul (MIT CSAIL Technical Paper, 2019; adopted with Dankrad Feist's PCS multiproofs in Ethereum Statelessness). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
