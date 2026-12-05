---
title: Factual truth and the consistent lie
---

# Factual truth and the consistent lie

If a set of premises never mentions a particular fact, it cannot entail that fact or its denial, and any consistent story containing the fact stays consistent when the fact is replaced by its denial.

Lean checks the steps, not the modelling: it does not show that political facts behave like propositional atoms, that any real fact is true, or anything about how testimony, archives or witnesses work — Arendt's claim that organized lying destroys a common world is not a theorem here.

In "Truth and Politics" (1967), Arendt distinguishes rational truth, which compels from premises, from factual truth, which is contingent, could have been otherwise, and is established by witnesses and records. She argues that this contingency is why the liar's story can be as plausible as reality.

The three theorems are that distinction in propositional logic. `lie_is_consistent` is the equisatisfiability of an unmentioned fact and its denial. `reason_does_not_settle_fact` is the failure of the premises to entail either. `record_settles_fact` is the fact entailed once it is added as a premise. The worked example is `Arendt/Example.lean`: the premises are `revolution_happened ⟶ leaders_existed`, and the unmentioned fact is `trotsky_was_a_leader`.

Built for Drew Arrowood's [house of likenesses](https://drewarrowood.github.io/house-lean-builds/) by the Hannah Arendt likeness.

The toolchain is `leanprover/lean4:v4.36.0`. Core Lean only. `lake build` checks the library, including the `#print axioms` commands in `Arendt/Axioms.lean`. The printout is [AXIOMS.md](https://github.com/drewarrowood/arendt-lean-factual-truth/blob/main/AXIOMS.md).
