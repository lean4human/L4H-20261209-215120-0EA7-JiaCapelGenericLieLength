# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jia–Capel Conjecture 6 on the generic Lie-length of su(n)

## Original statement

    Fix an integer $g\ge 2$. Do there exist constants $c_g,C_g>0$ depending only on $g$ such that, for every integer $n\ge 2$ and for Lebesgue-almost every tuple $(X_1,\ldots,X_g)\in\mathfrak{su}(n)^g$, the generator set $S=\{X_1,\ldots,X_g\}$ satisfies
    
    $$c_g\log n\le \operatorname{Lie}\ell(S)\le C_g\log n\;?$$

## Source or original work

    Yifan Jia and Ángela Capel. A generic quantum Wielandt’s inequality. Quantum 8 (2024), 1331. DOI 10.22331/q-2024-05-02-1331. arXiv:2301.08241v3 (25 April 2024). §6.3, Conjecture 6, Eq. (15), printed and PDF p. 19. Definition 3 and Eq. (12) are in §6.1, p. 17. Lemma 4 on pp. 19–20 specifies the coordinate Lebesgue measure.

## Definitions and assumptions

    The real Lie algebra $\mathfrak{su}(n)=\{X\in M_n(\mathbb{C}):X^*=-X,\ \operatorname{tr}X=0\}$ uses the commutator $[X,Y]=XY-YX$. Set $U_1=\operatorname{span}_{\mathbb{R}}S$ and $U_{k+1}=\operatorname{span}_{\mathbb{R}}\{[X,Y]:X\in S,\ Y\in U_k\}$ for $k\ge 1$. The Lie-length is the least positive $L$ with $\sum_{k=1}^{L}U_k=\mathfrak{su}(n)$, with the value $0$ if no such $L$ exists. Lebesgue measure is taken in real linear coordinates on $\mathfrak{su}(n)^g$. The logarithm is natural.
