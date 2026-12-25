# Introduction

This project formalizes a Hoare logic for local reasoning about classical-quantum programs. The complete work can be found in our paper [Local Reasoning about Probabilistic Behaviour for Classical-Quantum Programs](https://doi.org/10.48550/arXiv.2308.04741).

# Installation

CoqQLR is currently compatible with Coq 8.18.

First, download the project:

```bash
git clone https://github.com/fox9909/CoqQLR.git
```

After that, run `make` on the command line. If no errors occur, the installation is complete.

# Structure

The diagram shows the main dependencies between source files and libraries. An arrow from A to B means that A depends on B.

![The relationship between different files](./Figures/Relationship.svg)

* **QuantumLib** contains files from [QuantumLib](https://github.com/inQWIRE/QuantumLib.git), a Coq library for reasoning about quantum programs. We primarily use the following three files.
  + **Summation**: summation operations.
  + **Matrix**: matrix computations.
  + **Quantum**: quantum computing.

* **QState**: State definitions and lemmas.

  + **Basic**: Definitions of basis vectors and corresponding lemmas.

  + **Mixed_State**: Definitions of partial density operators and corresponding lemmas.

  + **QState_L**: Definitions of classical states, quantum states, states, and distribution states, along with associated lemmas.

  + **Reduced**: Definitions and lemmas for state restriction.

* **QIMP** formalizes the classical–quantum programming language.

  + **QIMP_L** defines the syntax and semantics of programs.

  + **Ceval_Prop** establishes properties of program semantics, including linearity and commutation with the restriction of distributions.

* **QAssert** formalizes the assertion language.

  + **QAssert_L** defines the syntax and semantics of assertions and proves basic properties of the satisfaction relation.

  + **QSepar** proves properties of the satisfaction relation concerning state restriction and the product structure of quantum states.

* **QRule** formalizes the inference rules and proves their soundness.

  + **QRule_I_L** defines the validity of Hoare triples (`hoare_triple`) and proves the general inference rules and the rules for classical commands.

  + **QRule_Q_L** proves the rules for quantum initialization, unitary operations, and measurement.

  + **QRule_E_L** defines entailment between assertions and proves the entailment rules.

  + **QFrame** establishes when program execution preserves an assertion and uses this result to prove the quantum frame rule and its variants.

* **Examples** contains correctness proofs for the `addM` program, Bell-pair purification, the HHL algorithm, the order-finding algorithm (`OF`), and Shor's algorithm.

  + **Purify** verifies a single purification block and extends the proof to multiple independent blocks.

  + **ContFrac** provides the continued fraction algorithm used by `OF.v`. Its formalization is adapted from [SQIR](https://github.com/inQWIRE/SQIR.git).
