import Arendt.Formula

/-
Factual truth as a propositional atom.

If no premise mentions `f`, a valuation may be flipped at `f` without losing
the premises. A consistent story that contains `f` therefore stays consistent
when `f` is replaced by its denial, and the premises entail neither. The atom
is entailed only when it is itself a premise.
-/

/--
If `f` is not mentioned in `T`, then `T` together with the fact `f` is
satisfiable if and only if `T` together with the denial `¬f` is satisfiable.
Each direction flips a satisfying valuation at `f`.
-/
theorem lie_is_consistent {α : Type} [DecidableEq α] {T : List (Formula α)} {f : α}
    (hT : ∀ φ ∈ T, ¬ φ.mentions f) :
    Satisfiable (Formula.var f :: T) ↔ Satisfiable (Formula.neg (Formula.var f) :: T) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.flip f, ?_⟩
    intro φ hφ
    cases hφ with
    | head =>
      have hvf : v f = true := hv (Formula.var f) (List.Mem.head _)
      rw [Formula.eval, Formula.eval, Valuation.flip_self, hvf, Bool.not_not]
    | tail _ hmem =>
      rw [eval_flip_of_not_mentions v f φ (hT φ hmem)]
      exact hv φ (List.Mem.tail _ hmem)
  · rintro ⟨v, hv⟩
    refine ⟨v.flip f, ?_⟩
    intro φ hφ
    cases hφ with
    | head =>
      have hnot : Bool.not (v f) = true :=
        hv (Formula.neg (Formula.var f)) (List.Mem.head _)
      have hvf : v f = false := by
        cases hf : v f with
        | false => rfl
        | true =>
          rw [hf] at hnot
          exact nomatch hnot
      rw [Formula.eval, Valuation.flip_self, hvf]
      rfl
    | tail _ hmem =>
      rw [eval_flip_of_not_mentions v f φ (hT φ hmem)]
      exact hv φ (List.Mem.tail _ hmem)

/--
Premises that do not mention `f`, and that are satisfiable, entail neither
`f` nor `¬f`. The same flip produces a model of `T` on which the atom has the
other truth value, so neither literal is forced.
-/
theorem reason_does_not_settle_fact {α : Type} [DecidableEq α]
    {T : List (Formula α)} {f : α}
    (hT : ∀ φ ∈ T, ¬ φ.mentions f) (hSat : Satisfiable T) :
    ¬ (T ⊨ Formula.var f) ∧ ¬ (T ⊨ Formula.neg (Formula.var f)) := by
  rcases hSat with ⟨v, hv⟩
  have hvFlip : Models (v.flip f) T := models_flip hT hv
  constructor
  · intro hEnt
    have h1 : v f = true := hEnt v hv
    have h2 : v.flip f f = true := hEnt (v.flip f) hvFlip
    rw [Valuation.flip_self, h1] at h2
    exact nomatch h2
  · intro hEnt
    have h1 : Bool.not (v f) = true := hEnt v hv
    have h2 : Bool.not (v.flip f f) = true := hEnt (v.flip f) hvFlip
    rw [Valuation.flip_self, Bool.not_not] at h2
    rw [h2] at h1
    exact nomatch h1

/--
Adding the testimony `var f` as a premise entails `var f`. The fact enters
only as a premise: compare `reason_does_not_settle_fact`, where the same atom
is not among the premises and is not entailed.
-/
theorem record_settles_fact {α : Type} (T : List (Formula α)) (f : α) :
    (Formula.var f :: T) ⊨ Formula.var f :=
  fun _v hv => hv (Formula.var f) (List.Mem.head _)
