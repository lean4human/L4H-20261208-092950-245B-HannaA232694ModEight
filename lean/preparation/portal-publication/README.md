# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s modulo 8 conjecture for OEIS A232694

## Original statement

    Let \(A(x)\) be the formal power series in \(\mathbb{Q}[[x]]\) specified by
    \[
    A(0)=1,\qquad A'(x)=A\bigl(x(A'(x))^4\bigr).
    \]
    The normalized equation has a unique formal solution. For every integer \(n\ge 0\), put \(a(n)=n!\,[x^n]A(x)\). Hanna’s conjecture asserts that all these values are integers and satisfy
    \[
    a(n)\equiv 1\pmod{8}\qquad(n\ge 0).
    \]

## Source or original work

    Paul D. Hanna, OEIS A232694, revision 7 (3 December 2013), NAME and the second assertion under CONJECTURES in COMMENTS.

## Definitions and assumptions

    Here \(A'\) is the formal derivative and \([x^n]\) extracts the ordinary coefficient of degree \(n\). The inner series \(x(A'(x))^4\) has zero constant term, so the formal substitution is defined. The congruence is taken in \(\mathbb Z\).
