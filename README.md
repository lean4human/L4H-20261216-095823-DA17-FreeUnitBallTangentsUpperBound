# Near-cubic upper bound for unit-ball tangents

## Original statement

For every $\epsilon>0$ there is a constant $B>0$ such that for all sufficiently large $n$, every family of $n$ unit balls in general position has at most $B n^{3+\epsilon}$ free tangents.

## Source or original work

Agarwal, Aronov, Koltun and Sharir prove the upper bound in Theorem 1.1. Rubin later covers arbitrary radii and counts isolated free tangents. Every tangent counted here is isolated.

## Definitions and assumptions

A free tangent is an unoriented affine line in real three-space meeting four distinct closed unit balls in one point each and missing all remaining balls. General position means only finitely many common tangent lines for each four balls and no common tangent for any five.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Lines Tangent to Four Unit Balls

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000061

File SHA-256: e86ea495b99d5d6595d41a8bee25a9b41c07e96c3e6174ebcb6a7eb18b489e58

Problem 61, Partial and Related Results, upper bound

In~\cite{aaks-laub3-05} it is established that
the number is $O(n^{3 + \epsilon})$ for any $\epsilon > 0$.
