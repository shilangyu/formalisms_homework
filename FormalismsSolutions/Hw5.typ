== Part 1

We show $"EVEN"(x) eq.triple exists y. y + y = x$ does not have an equivalent quantifier-free formulation by noticing that the solution set of $"EVEN"(x)$ is neither finite nor cofinite while any quantifier-free formula can only have a solution set that is either finite or cofinite.

*Definition* _$S$ is cofinite in $U$_: $quad quad U without S$ is finite.

We are in PrA which has $(0, S, +, =)$ over first-order logic. We shall assume the standard model for it under natural numbers.

Of course, the set of numbers satisfying $"EVEN"(x)$ are all the even numbers ${0, 2, 4, ...}$ of which there are infinitely many. The complement of even numbers are the odd numbers, of which there are inifintely many, So the solution set is neither finite nor cofinite.

Since we are looking for an equivalent quantifier-free formula, we can only use a single free variable: $x$. Notice that atoms in PrA can be expressed using $a_1 x + b_1 = a_2 x + b_2$ for $a_1, a_2, b_1, b_2 in NN$; we can add arbitrarily many constants and $x$s together, which is the same thing as multiplying $x$ by some constant and adding a constant. Equivalently we rewrite the equation as $(a_1 - a_2)x = b_2 - b_1$ and relabel $a = a_1 - a_2$ and $b = b_2 - b_1$ yielding $a x = b$. Let's consider the set of solutions to that equation:

+ If $a = 0$ and $b = 0$ then $NN$ is the solution set (cofinite)
+ If $a = 0$ and $b != 0$ then $emptyset$ is the solution set (finite)
+ If $a != 0$ then $cases({frac(b, a)} "if" a divides b, emptyset "otherwise")$ is the solution set (finite)

So all atoms in PrA have solution sets that are either finite or cofinite. To extend this argument to any quantifier-free FOL formula, we show inductively that if $F_1$ and $F_2$ have finite and/or cofinite solution sets, then so does $F_1 => F_2$.

+ If $F_1$ "is" finite and $F_2$ "is" finite, $F_1 => F_2$ "is" cofinite
+ If $F_1$ "is" finite and $F_2$ "is" cofinite, $F_1 => F_2$ "is" cofinite
+ If $F_1$ "is" cofinite and $F_2$ "is" finite, $F_1 => F_2$ "is" finite
+ If $F_1$ "is" cofinite and $F_2$ "is" cofinite, $F_1 => F_2$ "is" cofinite

So any quantifier-free formula in PrA has a finite or cofinite solution set. But $"EVEN"(x)$'s solution set is neither finite nor cofinite. So, it cannot be expressed in a quantifier-free fashion.

== Part 2
