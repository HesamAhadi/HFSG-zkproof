# HFSG-zkproof (Hardened $\pi_1$-Sound Edition)

Zero-Knowledge Proof of Handlebody Homotopy Spine Embedding in **Circom 2.1** + **Rust**.

## Security Upgrades Over Initial $H_1$ Version
1. **Closed the $g \ge 2$ Commutator Attack**: Replaced integer homology ($H_1$) unimodularity with exact non-abelian $\pi_1(G) \twoheadrightarrow F_g$ surjectivity via a free-group stack reduction gadget. Combined with $\beta_1(G) = g$, the Hopfian property of $F_g$, and Whitehead's theorem, this proves $\pi_1(G) \cong \pi_1(N)$ for all $g \ge 1$ without Hadamard bounds or field overflow.
2. **Completed Spanning Arborescence R1CS**: Enforced root membership, edge-endpoint incidence, strict height increment, and exact in-degree constraints.
3. **Fixed Circom 2.1 Compilation & Public Inputs**: Fixed signal declarations, strictly quadratic R1CS forms, and explicit `public [inN_v, inN_e, ends, edge_label]`.
4. **Real Cycle Extraction & Nielsen Solver in Rust**: Replaced stubbed cycle flow logic with BFS tree-path cycle extraction, Nielsen reduction in $F_g$, and automated Circom `input.json` generation with unit tests.

## Quick Start
```powershell
cargo test
cargo run
circom circuit.circom --r1cs --wasm --sym
```