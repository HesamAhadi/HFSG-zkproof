# HFSG-zkproof (Hardened $\pi_1$-Sound Edition)

Zero-Knowledge Proof of Handlebody Homotopy Spine Embedding in **Circom 2.2** + **Rust** + **Groth16 (`snarkjs`)**.

## Security Upgrades Over Initial $H_1$ Version
1. **Closed the $g \ge 2$ Commutator Attack**: Replaced integer homology ($H_1$) unimodularity with exact non-abelian $\pi_1(G) \twoheadrightarrow F_g$ surjectivity via a free-group stack reduction gadget. Combined with $\beta_1(G) = g$, the Hopfian property of $F_g$, and Whitehead's theorem, this proves $\pi_1(G) \cong \pi_1(N)$ for all $g \ge 1$ without Hadamard bounds or field overflow.
2. **Completed Spanning Arborescence R1CS**: Enforced root membership, edge-endpoint incidence, strict height increment, and exact in-degree constraints.
3. **Real Cycle Extraction & Nielsen Solver in Rust**: Zero-dependency Rust witness generator with BFS tree-path cycle extraction, Nielsen reduction in $F_g$, and unit tests (including rejection of the $H_1$ commutator attack).

## Measured End-to-End Benchmarks (Genus-2 Twisted Spine, BN128)
- **Compiler:** `circom 2.2.3` (`9,299` R1CS constraints, `8,888` wires, `56` public / `222` private inputs)
- **Groth16 Proving (`snarkjs`):** `544 ms` | Proof size: `803 bytes`
- **Groth16 Verification:** `334 ms` (`snarkJS: OK!`)

## Quick Start
```powershell
cargo test --offline
cargo run --offline
circom circuit.circom --r1cs --wasm --sym -o build
node build/circuit_js/generate_witness.js build/circuit_js/circuit.wasm input.json build/witness.wtns
```
