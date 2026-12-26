# The fifth distinct sum of interchanged power towers and its digit count

## Original statement

The fifth distinct sum of the form $T(x,y)+T(y,x)$ is $T(2,5)+T(5,2)=2^{65536}+3125$. Its decimal expansion has $19729$ digits.

## Source or original work

Marco Ripà identified the next pair of inputs and reported the decimal length in a comment on the sequence.

## Definitions and assumptions

For integers $b\ge2$ put $T(b,0)=1$ and $T(b,h+1)=b^{T(b,h)}$ for $h\ge0$. For integers $x,y\ge2$ let $S(x,y)=T(x,y)+T(y,x)$. List the distinct values of $S$ in increasing order starting at index $1$. The two inputs may coincide.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Marco Ripà on sums of power towers with base and height interchanged

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A398/A398339.seq

Paper 6b2f0fc4261a73f3bc59e1c8 / 3 / root

SHA-256: 43d37952f029388fa5fb5eb374919425c011f5398d8a15807bcf4709db4a3f46

Marco Ripà, OEIS A398339, revision twenty three, lines three through five, value and decimal length of the fifth term.

%N A398339 Numbers of the form x^^y + y^^x, where x and y are integers greater than 1 and ^^ denotes tetration.
%C A398339 Subsequence of A399068.
%C A398339 The rapid growth of tetration is why a(5) = 2^^5 + 5^^2 already has 19729 digits.
