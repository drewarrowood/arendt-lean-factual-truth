import Arendt.TruthPolitics

/-
A list that mentions two atoms, and a third atom that it does not mention.
The omission check is `decide`. Satisfiability is an explicit valuation, and
the denial of the fact is the flip of that valuation.
-/

inductive Atom : Type where
  | revolution_happened
  | leaders_existed
  | trotsky_was_a_leader
  deriving DecidableEq

open Formula

def revolution_happened : Formula Atom := .var .revolution_happened
def leaders_existed : Formula Atom := .var .leaders_existed

infixr:60 " ⟶ " => Formula.imp

def T : List (Formula Atom) := [revolution_happened ⟶ leaders_existed]

def f : Atom := .trotsky_was_a_leader

/-- The premises hold, and the unmentioned atom is true. -/
def vRecord : Valuation Atom
  | .revolution_happened => true
  | .leaders_existed => true
  | .trotsky_was_a_leader => true

/-- The same premises, with the unmentioned atom denied. -/
def vDenial : Valuation Atom
  | .revolution_happened => true
  | .leaders_existed => true
  | .trotsky_was_a_leader => false

theorem vRecord_models : Models vRecord T := by
  intro φ hφ
  cases hφ with
  | head => rfl
  | tail _ h => cases h

theorem vDenial_models : Models vDenial T := by
  intro φ hφ
  cases hφ with
  | head => rfl
  | tail _ h => cases h

/-- The denial valuation is the flip, at `f`, of the record valuation. -/
theorem vDenial_is_flip (a : Atom) : vDenial a = vRecord.flip f a := by
  cases a <;> rfl

theorem T_satisfiable : Satisfiable T :=
  ⟨vRecord, vRecord_models⟩

/-- No premise mentions `f`. A finite check, closed by `decide`. -/
theorem T_omits_f : ∀ φ ∈ T, ¬ φ.mentions f := by
  decide

/-- Theorem B, on this list: the premises settle neither the fact nor its denial. -/
theorem story_reason_does_not_settle :
    ¬ (T ⊨ .var f) ∧ ¬ (T ⊨ .neg (.var f)) :=
  reason_does_not_settle_fact T_omits_f T_satisfiable

/-- Theorem A, on this list: the fact and its denial are equisatisfiable over `T`. -/
theorem story_lie_is_consistent :
    Satisfiable (.var f :: T) ↔ Satisfiable (.neg (.var f) :: T) :=
  lie_is_consistent T_omits_f
