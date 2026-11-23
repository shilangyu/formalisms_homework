-- For fun all proofs are just terms

namespace Warmup

/-! ## 0. Live Intro -/

example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩

theorem imp_elim (P Q : Prop) (hpq : P → Q) (hp : P) : Q := hpq hp

-- set_option pp.proofs true in
-- #print imp_elim

/-! ## 1. Implication and "for all" -/

example (P : Prop) : P → P := id

example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) : P → R := fun hp => hqr (hpq hp)

example (p q : Nat → Prop) (h : ∀ n, p n → q n) (h3 : p 3) : q 3 := h _ h3

/-! ## 2. And, or -/

example (P Q : Prop) : P ∧ Q → Q ∧ P := fun ⟨hp, hq⟩ => ⟨hq, hp⟩

example (p q : Nat → Prop) (h : ∀ n, p n ∧ q n) : ∀ n, q n := fun n => (h n).right


example (P Q : Prop) : P ∨ Q → Q ∨ P := fun
  | Or.inl hp => Or.inr hp
  | Or.inr hq => Or.inl hq


/-! ## 3. Not, and False

`¬P` *is* `P → False`: a proof of `¬P` turns a proof of `P` into a proof of `False`. -/

example (P Q : Prop) (hpq : P → Q) (hnq : ¬Q) : ¬P := fun hp => hnq (hpq hp)

example (P Q : Prop) (hp : P) (hnp : ¬P) : Q := False.elim (hnp hp)

example (P : Prop) : ¬(P ∧ ¬P) := fun ⟨hp, hnp⟩ => hnp hp

/-! ## 4. There exists -/

example : ∃ n : Nat, n + n = 6 := ⟨3, Eq.refl _⟩

example (p q : Nat → Prop) (h : ∃ n, p n ∧ q n) : ∃ n, q n :=
  let ⟨n, hpq⟩ := h
  ⟨n, hpq.right⟩


example (p : Nat → Prop) (h : ¬∃ n, p n) : ∀ n, ¬p n := fun n hp => h ⟨n, hp⟩

/-! ## 5. Predicates

A predicate `S : A → Prop` says for each `x : A` whether it holds. `S x` means "`x` is in `S`",
and `fun x => S x ∧ T x` is the intersection of `S` and `T`. -/

section Predicates

variable {A : Type}

/-- `S` is contained in `T`: every `x` that satisfies `S` satisfies `T`. -/
def Sub (S T : A → Prop) : Prop := ∀ x, S x → T x

example (S T : A → Prop) : Sub (fun x => S x ∧ T x) (fun x => T x ∧ S x) := fun _ => fun ⟨hs, ht⟩ => ⟨ht, hs⟩

example (S T U : A → Prop) (hSU : Sub S U) (hTU : Sub T U) :
    Sub (fun x => S x ∨ T x) U := fun x => fun | Or.inl hs => hSU x hs | Or.inr ht => hTU x ht

theorem Sub.trans {S T U : A → Prop} (hST : Sub S T) (hTU : Sub T U) : Sub S U :=
  fun x hs => hTU x (hST x hs)

end Predicates

/-! ## 6. Orders and chains -/

/-- `x` is above every element of `B`. -/
def IsUpperBound (B : Nat → Prop) (x : Nat) : Prop := ∀ y, B y → y ≤ x

/-- `f` preserves `≤`. The braces `{x y}` mean: `x` and `y` are filled in from `hxy` when you
write `hf hxy`. -/
def Monotone (f : Nat → Nat) : Prop := ∀ {x y}, x ≤ y → f x ≤ f y

/- transitivity on natural numbers -/

example (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := Nat.le_trans hab hbc

example (B : Nat → Prop) (x z : Nat) (hx : IsUpperBound B x) (hxz : x ≤ z) :
    IsUpperBound B z := fun y hb => Nat.le_trans (hx y hb) hxz

example (B : Nat → Prop) (x y : Nat) (hxB : B x) (hx : IsUpperBound B x)
    (hyB : B y) (hy : IsUpperBound B y) : x = y := Nat.le_antisymm (hy x hxB) (hx y hyB)


example (f g : Nat → Nat) (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => f (g x)) := (hg · |> hf)

example (f : Nat → Nat) (hf : Monotone f) (x y : Nat) (hx : x ≤ f x) (hxy : x ≤ y) :
    x ≤ f y := Nat.le_trans hx (hf hxy)

/-! ## 7. Classes

A **class** is a bundle of operations and laws.

* `class Preorder (A : Type) where …` declares what a preorder on `A` consists of: a relation
  `le`, and proofs that it is reflexive and transitive.
* `instance : Preorder Nat where …` supplies one for `Nat`. The preorder laws are proofs, so
  building an instance means proving them.
* `[Preorder A]` in a theorem means "for every `A` that has an instance". When the theorem is
  used, Lean finds the instance by itself.
* The fields are used by name: `le_refl x : x ≼ x`. (`export` makes them available without the
  `Preorder.` prefix.)
* `class PartialOrder (A : Type) extends Preorder A` adds a law: every partial order is a
  preorder, and has everything a preorder has.

-/

section Classes

class Preorder (A : Type) where
  le : A → A → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z

-- for ≼, write `\preceq`
infix:50 " ≼ " => Preorder.le

export Preorder (le_refl le_trans)

/-- **7.1** Make `Nat` a preorder. The proofs exist already, as `Nat.le_refl` and
`Nat.le_trans`. -/
instance : Preorder Nat where
  le m n := m ≤ n
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans

/-- **7.2** Predicates, ordered by `Sub`, form a preorder. `Sub.trans` from §5 is a proof you can
use. -/
instance {A : Type} : Preorder (A → Prop) where
  le := Sub
  le_refl := fun _ _ => id
  le_trans := Sub.trans

variable {A : Type}

/-- **7.3** This holds in *every* preorder, so the only facts about `≼` you can use are
`le_refl` and `le_trans`. -/
theorem le_trans3 [Preorder A] {a b c d : A} (hab : a ≼ b) (hbc : b ≼ c) (hcd : c ≼ d) :
    a ≼ d := le_trans (le_trans hab hbc) hcd

/-- **7.4** On predicates, `≼` is the instance's `le`, which is `Sub`. -/
example (S T : A → Prop) : (fun x => S x ∧ T x) ≼ S := fun _ b => b.1

class PartialOrder (A : Type) extends Preorder A where
  le_antisymm : ∀ {x y : A}, x ≼ y → y ≼ x → x = y

export PartialOrder (le_antisymm)

/-- `x` is a greatest element -/
def IsTop [Preorder A] (x : A) : Prop := ∀ y, y ≼ x

/-- **7.5** A partial order has at most one greatest element. -/
theorem IsTop.unique [PartialOrder A] {x y : A} (hx : IsTop x) (hy : IsTop y) : x = y := le_antisymm (hy x) (hx y)

end Classes

/-! ## ★ Bonus -/

example (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R) := ⟨
  fun ⟨hp, hqr⟩ => match hqr with | .inl hq => .inl ⟨hp, hq⟩ | .inr hr => .inr ⟨hp, hr⟩,
  fun | .inl ⟨hp, hq⟩ => ⟨hp, .inl hq⟩ | .inr ⟨hp, hr⟩ => ⟨hp, .inr hr⟩
⟩

/-- `omega` can solve this lemma after an `intro`.

    Try solving this without `omega` by looking up lemmas on

    https://loogle.lean-lang.org

    *Hint*: The condition n % k = 0 is equivalent to saying that k divides n, written k ∣ n in
    Lean. Careful: ∣ (`\dvd`) is not the same symbol as | (pipe)

    Try to prove the result using divisibility instead of remainders. Recall that 2 and 3 are
    coprime.

    On Loogle, you can search for strings (e.g. "mod") or patterns, e.g.

    _ % _ = 0

    if you want to mention the same variable more than once, you can use named metavariables
    instead of underscores:

    ?k ∣ ?n ↔ ?n % ?k = 0
-/

example : Sub (fun n : Nat => n % 2 = 0 ∧ n % 3 = 0) (fun n => n % 6 = 0) := fun _ ⟨h2, h3⟩ =>
  Nat.dvd_iff_mod_eq_zero.mp
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Eq.refl _) (Nat.dvd_iff_mod_eq_zero.mpr h2) (Nat.dvd_iff_mod_eq_zero.mpr h3))

/-- Cantor: no function from `A` to its predicates hits every predicate.

    *Hint*: you can define a predicate `S` using `let S : A → Prop := fun a => ...`
-/
example (A : Type) (f : A → A → Prop) : ¬∀ S : A → Prop, ∃ a, f a = S := fun h =>
  let S : A → Prop := fun a => ¬ f a a
  let ⟨a, ha⟩ := h S
  let heq := congrFun ha a
  let h_iff : f a a ↔ ¬ f a a := Iff.intro (Eq.mp heq) (Eq.mp (Eq.symm heq))
  let hnfaa : ¬ f a a := fun hfaa => h_iff.mp hfaa hfaa
  hnfaa (h_iff.mpr hnfaa)

end Warmup
