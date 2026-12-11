# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dekking–Keane Conjecture 1 on mirror invariance of the two-block Thue–Morse language

## Original statement

    For every finite binary word $w$ that occurs as a contiguous factor of $x^{(00)}$, its letterwise complement $\overline{w}$, obtained by replacing each letter $a$ by $1-a$, also occurs as a factor of $x^{(00)}$.
    
    Equivalently, writing $x=x^{(00)}$, for every length $m\in\mathbb{N}$ and every starting index $i\in\mathbb{N}$, there exists a starting index $j\in\mathbb{N}$ such that $x_{j+k}=1-x_{i+k}$ for every $0\le k<m$.

## Source or original work

    Michel Dekking and Mike Keane, Two-block substitutions and morphic words, first arXiv version, 28 February 2022. Section 4, page 5 for the substitution and fixed point, and page 6 for the definition of mirror invariance and Conjecture 1.

## Definitions and assumptions

    Let $\mathbb{N}=\{0,1,2,\ldots\}$. Let $x=x^{(00)}$ be the one-sided binary fixed point beginning with $00$ of the substitution below from the first arXiv version. Starting at index zero, apply the rule to successive disjoint pairs and concatenate their images.
    
    $$
    \kappa_{\mathrm{TM}}(00)=001,\qquad
    \kappa_{\mathrm{TM}}(01)=010,\qquad
    \kappa_{\mathrm{TM}}(10)=101,\qquad
    \kappa_{\mathrm{TM}}(11)=110.
    $$
    
    Equivalently, $x_0=x_1=0$ and the following recurrences hold for every $n\in\mathbb{N}$.
    
    $$
    x_{3n}=x_{2n},\qquad
    x_{3n+1}=x_{2n+1},\qquad
    x_{3n+2}=1-x_{2n+1}.
    $$
    
    A finite word $w$ of length $m$ occurs at index $i\in\mathbb{N}$ if $x_{i+k}=w_k$ for every $0\le k<m$.
