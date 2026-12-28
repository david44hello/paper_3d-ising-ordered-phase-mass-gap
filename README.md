# Ordered 3D Ising Magnets Become a Gapped Quantum Field Theory Made Only of Particles

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/LSQHQ.RCZLB  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25700544  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25605182

## Abstract

Whether the zero-field ordered phases of the nearest-neighbor Ising model on ℤ³ have a gapped scaling limit made only of particles as temperature T approaches the critical temperature T_c from below has remained open. Using the energy-response length scale and critical spin normalization, we prove that the plus phase converges without passing to subsequences to a Euclidean-invariant, reflection-positive field with positive mean whose (2+1)-dimensional relativistic quantum field theory has one vacuum and a mass gap m ∈ (0, ∞); the minus phase reverses the field sign. Near T_c, we prove exponential decay of plus- and minus-phase truncated pair correlations uniformly at that scale, comparability of the correlation length to it, and regular variation as T ↑ T_c of the spontaneous magnetization and pure-phase susceptibility. We prove asymptotic completeness at all energies, with a unitary scattering matrix, a particle of mass m, and mass accumulation only at multi-particle sums. Together with earlier results above T_c at zero field and for nonzero rescaled fields, this proves completeness for the massive scaling limits of all translation-invariant pure states of this model at zero field or nonzero rescaled field.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/tree/main/lean

This is a **partial** Lean 4 (`v4.35.0`) formalization covering **Theorems 1.1 and 1.2** as conditional deductions from explicit cited external inputs (`Stage1InfraredInputs`, `AppAFull.LatticeInputs`, and `AppBFull.AppB2PriorInputs`); **Theorem 1.3 and Corollary 3.2 are not proved in this package.** For Theorem 1.1, the Lean statement treats the limiting field, reflection positivity, Osterwalder–Schrader Hilbert space, unique vacuum, and positive finite mass gap; it does not construct a relativistic Poincaré representation or prove asymptotic completeness, scattering, or locality. The command `lake comparator` checked that both proved theorems match the formal statements in `lean/Challenge.lean`, and the independent proof checker `nanoda 0.4.32` accepted the exported proofs. No own-paper steps are assumed, and only Lean's standard axioms are used (no custom axioms). See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact theorem table, cited inputs, and verification instructions.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-ising-ordered-phase-mass-gap/

## Contents

- `paper/3d_ising_ordered_phase_mass_gap_v4.pdf`: the paper (v4, 85 pages).
- `paper/3d_ising_ordered_phase_mass_gap_v4.tex`: its LaTeX source.
- `paper/figures/fig1_phase_diagram.pdf`, `paper/figures/fig2_mass_spectrum.pdf` (and `figures/`): vector figures for the LaTeX source.
- `lean/`: the partial Lean 4 formalization covering Theorems 1.1 and 1.2 (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `LICENSES/Apache-2.0.txt`: licensing terms and notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`, `figures/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 work and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier adapted Lean material identified in `NOTICE` retains its original Apache-2.0 grant (see `LICENSE`, `NOTICE`, and `LICENSES/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 15:32:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 18:40:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981467** (`2026-12-24 20:08:08 UTC`)
- **`v3-lean`** — [`timestamps/v3-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v3-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v3-lean/SHA256SUMS.txt) (255 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 23:20:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981908** (`2026-12-28 00:00:40 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 10:20:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981544** (`2026-12-25 10:52:11 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-ising-ordered-phase-mass-gap/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 23:50:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981908** (`2026-12-28 00:00:40 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
