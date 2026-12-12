== Part 1

=== (i)


`PRED`:

$
  lambda x_0 . lambda x_1 . lambda x_2 . x_0 (lambda x_3 . lambda x_4 . x_4 (x_3 x_1)) (lambda x_3 . x_2) (lambda x_3 . x_3)
$

`MULT`:

$
  lambda x_0 . lambda x_1 . lambda x_2 . x_0 (x_1 x_2)
$

=== (ii)

In my Lean worksheet `#eval eval 2000 (cFact # (cSucc # (cSucc # (cSucc # c0)))) == churchNum 6` evaluates to true. This takes 911 reduction steps (leftmost outer $beta$-reductions), I am not sure if we are expected to show these reductions? Anyway, I attach the lean worksheet with the shown equality and I show an intuitive simplified version below:


$
  "FACT" (S^3 0) &->^* "FACT" c_3 && "by" S^3 0 ->^* c_3 \
  &->^* "IF" ("ZERO" c_3) c_1 ("MULT" c_3 ("FACT" ("PRED" c_3))) && "unfold" Y \
  &->^* "MULT" c_3 ("FACT" ("PRED" c_3)) && "ZERO" c_3 ->^* "FALSE" \
  &->^* "MULT" c_3 ("FACT" c_2) && "PRED" c_3 ->^* c_2 \
  &->^* "MULT" c_3 ("MULT" c_2 ("FACT" c_1)) && "unfold" "FACT" c_2, "PRED" c_2 ->^* c_1 \
  &->^* "MULT" c_3 ("MULT" c_2 ("MULT" c_1 ("FACT" c_0))) && "unfold" "FACT" c_1, "PRED" c_1 ->^* c_0 \
  &->^* "MULT" c_3 ("MULT" c_2 ("MULT" c_1 c_1)) && "ZERO" c_0 ->^* "TRUE", "FACT" c_0 ->^* c_1 \
  &->^* "MULT" c_3 ("MULT" c_2 c_1) && "MULT" c_1 c_1 ->^* c_1 \
  &->^* "MULT" c_3 c_2 && "MULT" c_2 c_1 ->^* c_2 \
  &->^* c_6 && "MULT" c_3 c_2 ->^* c_6
$


== Part 2

I derive these from a Lean program which transforms lambda terms to SKI calculus using bracket abstraction.

`Y`:

$
  S (S (S (K S) (S (K K) I)) (K (S I I))) (S (S (K S) (S (K K) I)) (K (S I I)))
$

`FACT`:

$
  &S (S (S (K S) (S (K K) I)) (K (S I I))) (S (S (K S) (S (K K) I)) (K (S I I))) \
  &quad (S (K (S (S \
        &quad quad (S (K (S (S (K S) (S (K (S (K S))) \
                  &quad quad quad (S (K (S (K K))) (S (S (K S) (S (K K) I)) (K I))))) (K (K I)))) \
          &quad quad quad (S (K (S (S I (K (K (K I)))) (K (S (K K) I)))) I)) \
        &quad quad (K (S (K (S (S (K S) (S (K K) I)))) \
            &quad quad quad (S (S (K S) (S (K (S (K S))) \
                  &quad quad quad quad (S (K (S (K K))) (S (S (K S) (S (K K) I)) (K I))))) (K (K I))) \
            &quad quad quad (K I))))) \
    &quad (S (K (S (S (K (S (S (K S) (S (K K) (S (K S) (S (K K) I)))) \
                &quad quad quad (K (S (S (K S) (S (K K) I)) (K I))))) I))) \
      &quad quad (S (S (K S) (S (K K) I)) (K (S (K (S (S (K S) (S (K (S (K S))) \
                    &quad quad quad (S (S (K S) (S (K (S (K S))) (S (K (S (K K))) \
                            &quad quad quad quad (S (S (K S) (S (K K) I)) \
                              &quad quad quad quad quad (K (S (K (S (K (S I)))) \
                                  &quad quad quad quad quad quad (S (K (S (K K))) (S (K (S I)) (S (K K) I))))))))) \
                      &quad quad quad quad (K (K (S (K K) I)))))) \
                &quad quad quad (K (K (K I))))) I)))))\
$
