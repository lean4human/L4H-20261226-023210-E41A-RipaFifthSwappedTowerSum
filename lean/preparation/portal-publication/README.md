# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The fifth distinct sum of interchanged power towers and its digit count

## Original statement

    The fifth distinct sum of the form $T(x,y)+T(y,x)$ is $T(2,5)+T(5,2)=2^{65536}+3125$. Its decimal expansion has $19729$ digits.

## Source or original work

    Marco Ripà identified the next pair of inputs and reported the decimal length in a comment on the sequence.

## Definitions and assumptions

    For integers $b\ge2$ put $T(b,0)=1$ and $T(b,h+1)=b^{T(b,h)}$ for $h\ge0$. For integers $x,y\ge2$ let $S(x,y)=T(x,y)+T(y,x)$. List the distinct values of $S$ in increasing order starting at index $1$. The two inputs may coincide.
