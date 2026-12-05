/-
Propositional formulas, valuations, and the fact that evaluation depends only
on atoms a formula mentions. Flipping an unmentioned atom does not change the
value of a formula, and so does not change whether a list of such formulas holds.
-/

inductive Formula (α : Type) : Type where
  | var : α → Formula α
  | bot : Formula α
  | neg : Formula α → Formula α
  | and : Formula α → Formula α → Formula α
  | or : Formula α → Formula α → Formula α
  | imp : Formula α → Formula α → Formula α

abbrev Valuation (α : Type) := α → Bool

def Formula.eval {α : Type} (v : Valuation α) : Formula α → Bool
  | .var a => v a
  | .bot => false
  | .neg φ => !(φ.eval v)
  | .and φ ψ => φ.eval v && ψ.eval v
  | .or φ ψ => φ.eval v || ψ.eval v
  | .imp φ ψ => !(φ.eval v) || ψ.eval v

/-- `φ.mentions a` when the atom `a` occurs in `φ`. -/
def Formula.mentions {α : Type} : Formula α → α → Prop
  | .var b, a => b = a
  | .bot, _ => False
  | .neg φ, a => φ.mentions a
  | .and φ ψ, a => φ.mentions a ∨ ψ.mentions a
  | .or φ ψ, a => φ.mentions a ∨ ψ.mentions a
  | .imp φ ψ, a => φ.mentions a ∨ ψ.mentions a

/-- A Boolean recursion, kept in step with `mentions`, so finite checks can use `decide`. -/
def Formula.mentionsDec {α : Type} [DecidableEq α] :
    (φ : Formula α) → (a : α) → Decidable (φ.mentions a)
  | .var b, a =>
    if h : b = a then isTrue h else isFalse h
  | .bot, _ => isFalse (fun h => h.elim)
  | .neg φ, a => mentionsDec φ a
  | .and φ ψ, a =>
    match mentionsDec φ a, mentionsDec ψ a with
    | isTrue h, _ => isTrue (Or.inl h)
    | _, isTrue h => isTrue (Or.inr h)
    | isFalse hφ, isFalse hψ => isFalse fun
      | Or.inl h => hφ h
      | Or.inr h => hψ h
  | .or φ ψ, a =>
    match mentionsDec φ a, mentionsDec ψ a with
    | isTrue h, _ => isTrue (Or.inl h)
    | _, isTrue h => isTrue (Or.inr h)
    | isFalse hφ, isFalse hψ => isFalse fun
      | Or.inl h => hφ h
      | Or.inr h => hψ h
  | .imp φ ψ, a =>
    match mentionsDec φ a, mentionsDec ψ a with
    | isTrue h, _ => isTrue (Or.inl h)
    | _, isTrue h => isTrue (Or.inr h)
    | isFalse hφ, isFalse hψ => isFalse fun
      | Or.inl h => hφ h
      | Or.inr h => hψ h

instance Formula.instDecidableMentions {α : Type} [DecidableEq α]
    (φ : Formula α) (a : α) : Decidable (φ.mentions a) :=
  φ.mentionsDec a

instance Formula.instDecidablePredMentions {α : Type} [DecidableEq α]
    (φ : Formula α) : DecidablePred φ.mentions :=
  fun _ => inferInstance

instance Formula.instDecidablePredNotMentions {α : Type} [DecidableEq α] (f : α) :
    DecidablePred (fun φ : Formula α => ¬ φ.mentions f) :=
  fun _ => inferInstance

/-- Membership in a list is the set of premises. Order and repetition do not matter. -/
abbrev Models {α : Type} (v : Valuation α) (T : List (Formula α)) : Prop :=
  ∀ φ ∈ T, φ.eval v = true

abbrev Satisfiable {α : Type} (T : List (Formula α)) : Prop :=
  ∃ v, Models v T

/-- Semantic entailment: every valuation that satisfies `T` satisfies `φ`. -/
def Entails {α : Type} (T : List (Formula α)) (φ : Formula α) : Prop :=
  ∀ v, Models v T → φ.eval v = true

infixl:50 " ⊨ " => Entails

private theorem bool_and_congr {a b c d : Bool} (h₁ : a = c) (h₂ : b = d) :
    (a && b) = (c && d) := by
  subst h₁
  subst h₂
  rfl

private theorem bool_or_congr {a b c d : Bool} (h₁ : a = c) (h₂ : b = d) :
    (a || b) = (c || d) := by
  subst h₁
  subst h₂
  rfl

private theorem bool_imp_congr {a b c d : Bool} (h₁ : a = c) (h₂ : b = d) :
    (!a || b) = (!c || d) := by
  subst h₁
  subst h₂
  rfl

/-- Evaluation of `φ` is determined by the values of the atoms `φ` mentions. -/
theorem eval_depends_on_mentioned {α : Type} (v w : Valuation α) :
    (φ : Formula α) → (∀ a, φ.mentions a → v a = w a) → φ.eval v = φ.eval w
  | .var a, h => h a rfl
  | .bot, _ => rfl
  | .neg φ, h =>
    congrArg Bool.not (eval_depends_on_mentioned v w φ (fun a ha => h a ha))
  | .and φ ψ, h =>
    bool_and_congr
      (eval_depends_on_mentioned v w φ (fun a ha => h a (Or.inl ha)))
      (eval_depends_on_mentioned v w ψ (fun a ha => h a (Or.inr ha)))
  | .or φ ψ, h =>
    bool_or_congr
      (eval_depends_on_mentioned v w φ (fun a ha => h a (Or.inl ha)))
      (eval_depends_on_mentioned v w ψ (fun a ha => h a (Or.inr ha)))
  | .imp φ ψ, h =>
    bool_imp_congr
      (eval_depends_on_mentioned v w φ (fun a ha => h a (Or.inl ha)))
      (eval_depends_on_mentioned v w ψ (fun a ha => h a (Or.inr ha)))

/-- Replace the value of `f` by its Boolean denial and leave every other atom. -/
def Valuation.flip {α : Type} [DecidableEq α] (v : Valuation α) (f : α) : Valuation α :=
  fun a => if a = f then !(v f) else v a

theorem Valuation.flip_self {α : Type} [DecidableEq α] (v : Valuation α) (f : α) :
    v.flip f f = !(v f) := by
  unfold Valuation.flip
  split
  · rfl
  · next h => exact (h rfl).elim

theorem Valuation.flip_of_ne {α : Type} [DecidableEq α] {v : Valuation α} {a f : α}
    (hne : a ≠ f) : v.flip f a = v a := by
  unfold Valuation.flip
  split
  · next h => exact (hne h).elim
  · rfl

/-- If `φ` does not mention `f`, flipping `f` does not change `φ`. -/
theorem eval_flip_of_not_mentions {α : Type} [DecidableEq α]
    (v : Valuation α) (f : α) (φ : Formula α) (h : ¬ φ.mentions f) :
    φ.eval (v.flip f) = φ.eval v :=
  eval_depends_on_mentioned (v.flip f) v φ (fun _ ha =>
    Valuation.flip_of_ne (fun heq => h (heq ▸ ha)))

theorem models_flip {α : Type} [DecidableEq α] {T : List (Formula α)} {f : α}
    {v : Valuation α} (hT : ∀ φ ∈ T, ¬ φ.mentions f) (hv : Models v T) :
    Models (v.flip f) T := by
  intro φ hφ
  rw [eval_flip_of_not_mentions v f φ (hT φ hφ)]
  exact hv φ hφ
