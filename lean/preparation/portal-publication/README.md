# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kotowski–Kotowski Question 6.1 on constant-round quantum channel simulation with one ancillary qubit

## Original statement

    Do there exist a round bound $R_0\in\mathbb{N}$ and a success lower bound $q_0>0$ with the following property? For every finite dimension $d$ and every quantum channel $\Phi\colon M_d(\mathbb{C})\to M_d(\mathbb{C})$, there is a randomized adaptive protocol on $\mathbb{C}^d\otimes\mathbb{C}^2$ with at most $R_0$ projective measurement stages on every branch, whose successful map $S$ satisfies
    $$
    S(X)=q\,\Phi(X)\qquad\text{for all }X\in M_d(\mathbb{C})
    $$
    for some $q\ge q_0$. Thus the probability $q$ is the same for every input state of the chosen channel, and the conditional output on success is exactly $\Phi(\rho)$ for every input state $\rho$. The protocol and $q$ may depend on $d$ and $\Phi$.

## Source or original work

    Marcin Kotowski and Michal Kotowski, Randomized simulation of quantum channels using small ancilla, arXiv:2606.08784v1 (7 June 2026). §6, Question 6.1, printed and PDF p. 23. The first paragraph under “Open problems” in §1, p. 5, restates the question.

## Definitions and assumptions

    A quantum channel is a complex-linear, completely positive, trace-preserving map. The protocol samples a tree from a finite classical distribution. Each tree starts with one ancillary qubit in $|0\rangle$. At each internal node it applies a joint unitary and then a finite projective measurement. The outcome selects the next node. Each leaf declares success or failure. The successful map is the classical average of the unnormalized contributions from the successful leaves, with the ancillary qubit traced out.
