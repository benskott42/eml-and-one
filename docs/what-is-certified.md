# What "certified" means

The calculator runs every key as a circuit of one gate, `eml(x, y) = exp(x) − ln(y)`, and the
constant `1`. There are two ways it can show you the result of a circuit.

## Exact mode (the default)

Exact mode computes the circuit with interval arithmetic: for each value it keeps a small
rectangle in the complex plane that is guaranteed, with outward rounding, to contain the true
value. It starts at 120 digits and, if the digits are not yet decided, repeats at 240 and 480
(plus one wider read at 960 for a few cancellations).

It prints a digit only if the rectangle proves it. The real part and the imaginary part are
decided separately. So a printed result such as `1.414213562373` means every one of those digits
is proved, not that it is the rounding of a float. Nothing is "close enough": a value that would
need a guess is not shown.

This is a design rule with strong testing behind it, not a mathematical proof of the program:
the weekly fuzz compares every certified value with 2,500-digit mpmath, and Lean proves the
algorithms and the circuits, not the TypeScript code ([verification.md](verification.md)).

## A bound such as "|Re| < 10^−478"

Sometimes a part is so small that the rectangle contains 0 but the calculator cannot prove it is
exactly 0. Then it shows a bound instead of a number: `|Re| < 10^−478` or `|Im| < 10^−478` means
the absolute value of that part is less than 10^(−478), and the true value may be 0 or any tiny
number of that size. It is not a bare `0` on purpose. If the circuit proves a part is exactly 0
(for example `pi-pi`), you see `0`. Some exact zeros are still shown as a bound, for example
`6*i+(-6*i)`, because printing `0` would claim a zero sign the calculator does not follow. The
exponent depends on the working precision that decided it, so a smaller N means less precision
was used, not a different value.

## "Couldn't verify"

This means exact mode could not prove a value, so it prints no number. The causes are things like
a result on or next to a branch cut where the sign of a zero is not followed, a pole,
`inf − inf` (undefined), an overflow past the number range, or a read that ran out of nodes or
time. A refusal is never a wrong answer: it only means no certificate. Sometimes the true value
exists and is simple; the calculator still refuses rather than guess. The classes are in
[known-limitations.md](known-limitations.md).

## Hardware (float) mode

Float mode runs the same gates in ordinary 64-bit hardware floating point. It is fast and shows
what a normal calculator would, but it is not certified: it can round, overflow near 10^308,
underflow near 10^(−324), or lose a small part next to a large one. The calculator compares it with the
exact value to the 12 digits shown and, if they disagree by more than about 5×10^(−12) on either part (or
float dropped a part), keeps the float on screen and shows the exact value beside it. A float
that agrees to 12 digits is only checked to that depth, and is still not a certificate.
