import FibonacciHeron

/-!
# Formal Audit for `C10B` (`arXiv:2612.04719v1`)

Checks `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` via `#guard_msgs`
on every main exported theorem.
-/

/--
info: 'FibonacciHeron.harborth_kemnitz_5_5_8' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms FibonacciHeron.harborth_kemnitz_5_5_8

/--
info: 'FibonacciHeron.lemma_n_over_3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FibonacciHeron.lemma_n_over_3

/--
info: 'FibonacciHeron.pythagorean_sum_square_factorization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FibonacciHeron.pythagorean_sum_square_factorization

/--
info: 'FibonacciHeron.theorem_1_finite_small_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FibonacciHeron.theorem_1_finite_small_gap

/--
info: 'FibonacciHeron.finite_all_isosceles_fibonacci_heron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FibonacciHeron.finite_all_isosceles_fibonacci_heron
