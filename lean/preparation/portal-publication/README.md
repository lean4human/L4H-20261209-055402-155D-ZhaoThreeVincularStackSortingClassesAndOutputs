# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equal sorting classes and outputs of the 312, 31-2 and 3-12 stacks (Zhao’s Conjecture 5.1)

## Original statement

    For every integer $n\ge 1$, prove that the three sorting classes coincide.
    
    $$
    \operatorname{Sort}_n(\mathrm{SC}_{312})
    = \operatorname{Sort}_n(\mathrm{SC}_{31\text{-}2})
    = \operatorname{Sort}_n(\mathrm{SC}_{3\text{-}12}).
    $$
    
    Prove also that for every $\tau\in\operatorname{Sort}_n(\mathrm{SC}_{312})$ the three maps give the same output.
    
    $$
    \mathrm{SC}_{312}(\tau)
    = \mathrm{SC}_{31\text{-}2}(\tau)
    = \mathrm{SC}_{3\text{-}12}(\tau).
    $$

## Source or original work

    William Zhao posed both equalities in Conjecture 5.1 of Stack-sorting with Stacks Avoiding Vincular Patterns (arXiv:2410.17057v1, 19 October 2024), Section 5, p. 20.

## Definitions and assumptions

    Let $S_n$ be the set of permutations of $\{1,\ldots,n\}$, written as words. In a word $a$, a $312$ occurrence is a triple of positions $i<j<k$ with $a_j<a_k<a_i$. For $31\text{-}2$ require also $j=i+1$. For $3\text{-}12$ require also $k=j+1$.
    
    For each of these patterns $\sigma$, the map $\mathrm{SC}_{\sigma}$ starts with an empty stack and reads the input from left to right. It pushes the next letter if the resulting stack, read from top to bottom, avoids $\sigma$. Otherwise it pops the top letter to the output and retries the same input letter. Once the input is exhausted it pops the remaining stack to the output.
    
    The sorting class $\operatorname{Sort}_n(\mathrm{SC}_{\sigma})$ consists of the inputs in $S_n$ whose output avoids the classical pattern $231$, so the output has no positions $i<j<k$ with $a_k<a_i<a_j$. By the $231$-avoidance criterion for West's stack-sorting map $s$, these are exactly the inputs that $s\circ\mathrm{SC}_{\sigma}$ sends to the identity.
