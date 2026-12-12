/-!
# Lambda Calculus & SKI Combinator Calculus in Lean 4
Using de Bruijn indices for capture-avoiding substitution.
-/

-- ==========================================
-- 1. Untyped Lambda Calculus
-- ==========================================

inductive Term : Type where
  | var : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  deriving Repr, DecidableEq, Inhabited

infixl:65 " # " => Term.app

namespace Term

/-- Format a subscripted symbol `base_idx` or `base_(idx)` for Typst math mode. -/
private def typstSub (base : String) (idx : Nat) : String :=
  if idx < 10 then s!"{base}_{idx}" else s!"{base}_({idx})"

/--
Pretty-print a de Bruijn `Term` into Typst math syntax with distinct binder names.
- `depth`: number of enclosing `lam` binders (outermost is `x_0`, next is `x_1`, ...)
- `prec`: `0` (top/lam), `1` (left-assoc app), `2` (atom)
-/
private def toTypstAux (depth : Nat) (prec : Nat) : Term → String
  | var k =>
      if k < depth then
        typstSub "x" (depth - 1 - k)
      else
        typstSub "f" (k - depth)
  | lam body =>
      let binder := typstSub "x" depth
      let inner := s!"lambda {binder} . {toTypstAux (depth + 1) 0 body}"
      if prec > 1 then s!"({inner})" else inner
  | t1 # t2 =>
      let left := toTypstAux depth 1 t1
      let right :=
        match t2 with
        | _ # _ => s!"({toTypstAux depth 0 t2})"
        | lam _ => s!"({toTypstAux depth 0 t2})"
        | _     => toTypstAux depth 2 t2
      let expr := s!"{left} {right}"
      if prec > 1 then s!"({expr})" else expr

def toTypst (t : Term) : String :=
  s!"$ {toTypstAux 0 0 t} $"

/-- Shift free variables with index ≥ cutoff by `d`. -/
def shift (d : Int) (cutoff : Nat) : Term → Term
  | var k => if k < cutoff then var k else var (Int.toNat (k + d))
  | lam body => lam (shift d (cutoff + 1) body)
  | app t1 t2 => app (shift d cutoff t1) (shift d cutoff t2)

/-- Substitute `s` for variable `j` in `t`: `t[j := s]`. -/
def subst (j : Nat) (s : Term) : Term → Term
  | var k =>
      if k == j then s
      else if k > j then var (k - 1)
      else var k
  | lam body => lam (subst (j + 1) (shift 1 0 s) body)
  | app t1 t2 => app (subst j s t1) (subst j s t2)

/-- Single-step normal-order (leftmost-outermost) beta-reduction. -/
def step : Term → Option Term
  | app (lam body) arg => some (subst 0 arg body)
  | app t1 t2 =>
      match step t1 with
      | some t1' => some (app t1' t2)
      | none     => (step t2).map (app t1 ·)
  | lam body => (step body).map lam
  | var _ => none

def trace (fuel : Nat) (t : Term) : List Term :=
  t :: match fuel with
  | 0 => []
  | fuel' + 1 =>
      match step t with
      | some t' => trace fuel' t'
      | none    => []

/-- Multi-step fuel-bounded interpreter (normalizes to β-normal form). -/
def eval (fuel : Nat) (t : Term) : Term :=
  (trace fuel t).getLastD t

/-- Check if two terms reduce to the exact same normal form within `fuel` steps. -/
def reducesToSame (fuel : Nat) (t1 t2 : Term) : Bool :=
  eval fuel t1 == eval fuel t2

end Term

-- ==========================================
-- 2. SKI Combinator Calculus
-- ==========================================

inductive SKI : Type where
  | S : SKI
  | K : SKI
  | I : SKI
  | app : SKI → SKI → SKI
  deriving Repr, DecidableEq, Inhabited

namespace SKI

infixl:65 " ⬝ " => SKI.app

/-- Single-step weak head / leftmost-outermost SKI reduction. -/
def step : SKI → Option SKI
  | I ⬝ x => some x
  | (K ⬝ x) ⬝ _ => some x
  | ((S ⬝ x) ⬝ y) ⬝ z => some ((x ⬝ z) ⬝ (y ⬝ z))
  | e1 ⬝ e2 =>
      match step e1 with
      | some e1' => some (e1' ⬝ e2)
      | none     => (step e2).map (e1 ⬝ ·)
  | _ => none

/-- Multi-step fuel-bounded SKI evaluator. -/
def eval (fuel : Nat) (e : SKI) : SKI :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
      match step e with
      | some e' => eval fuel' e'
      | none    => e

/-- Standard translation from SKI combinators into de Bruijn Lambda Terms. -/
def toLambda : SKI → Term
  -- I = λx. x
  | I => .lam (.var 0)
  -- K = λx. λy. x
  | K => .lam (.lam (.var 1))
  -- S = λx. λy. λz. (x z) (y z)
  | S => .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
  | e1 ⬝ e2 => .app (toLambda e1) (toLambda e2)

/--
Checks whether an SKI term reduces to the same β-normal form as a target Lambda term.
(Note: Translating SKI to Lambda first is required because SKI normal forms
differ syntactically from Lambda normal forms due to extensionality / η-equivalence).
-/
def equivLambda (fuel : Nat) (s : SKI) (t : Term) : Bool :=
  Term.reducesToSame fuel (toLambda s) t

/--
Pretty-print an `SKI` term into Typst math syntax.
Precedence levels:
- `0`: top-level
- `1`: left-associative application (`#`)
- `2`: atomic (`S`, `K`, `I`, or parenthesized compound term)
-/
private def toTypstAux (prec : Nat) : SKI → String
  | .S => "S"
  | .K => "K"
  | .I => "I"
  | .app e1 e2 =>
      let left := toTypstAux 1 e1
      let right :=
        match e2 with
        | .app _ _ => s!"({toTypstAux 0 e2})"
        | _     => toTypstAux 2 e2
      let expr := s!"{left} {right}"
      if prec > 1 then s!"({expr})" else expr

/-- Convert an `SKI` combinator term into a Typst inline math string `$ ... $`. -/
def toTypst (e : SKI) : String :=
  s!"$ {toTypstAux 0 e} $"

end SKI

-- ==========================================
-- Lambda → SKI via Bracket Abstraction
-- ==========================================


inductive OpenSKI : Type where
  | var : Nat → OpenSKI
  | S : OpenSKI
  | K : OpenSKI
  | I : OpenSKI
  | app : OpenSKI → OpenSKI → OpenSKI
  deriving Repr, DecidableEq

namespace OpenSKI

/-- Shift free variable indices `≥ cutoff` by `d` (used when substituting under binders). -/
def shift (d : Int) (cutoff : Nat) : OpenSKI → OpenSKI
  | var k => if k < cutoff then var k else var (Int.toNat (k + d))
  | .app e1 e2 => .app (shift d cutoff e1) (shift d cutoff e2)
  | c => c

/-- Substitute `s` for variable `j` in `e` (capture-avoiding). -/
def subst (j : Nat) (s : OpenSKI) : OpenSKI → OpenSKI
  | var k =>
      if k == j then s
      else if k > j then var (k - 1)
      else var k
  | .app e1 e2 => .app (subst j s e1) (subst j s e2)
  | c => c

/--
Bracket abstraction `[x] e`: eliminates free occurrences of de Bruijn variable `x`
from `e` using `K`, `I`, and `S`, and shifts variables `> x` down by 1.
-/
def abstract (x : Nat) : OpenSKI → OpenSKI
  -- `[x] x = I`
  | var k =>
      if k == x then I
      else if k > x then .app K (var (k - 1))
      else .app K (var k)
  -- `[x] (e1 e2)`:
  -- If `x` does not occur free in `e1` or `e2`, use `K ⬝ e` (eta-style shortcut).
  -- Otherwise `S ⬝ ([x] e1) ⬝ ([x] e2)`.
  | .app e1 e2 =>
      let a1 := abstract x e1
      let a2 := abstract x e2
      -- Standard bracket abstraction:
      -- Note: if `a1` is `K • u` and `a2` is `K • v`, then `(S (K u) (K v)) z`
      -- reduces to `(u z) (v z)`, which is `K (u v) z`. Using `K` here keeps terms compact!
      match a1, a2 with
      | .app K u, .app K v => .app K (.app u v)
      | _, _ => .app (.app S a1) a2
  -- Combinators contain no free variables: `[x] c = K ⬝ c`
  | c => .app K c

/-- Convert an `OpenSKI` term with no free variables into a closed `SKI` term. -/
def toClosed? : OpenSKI → Option SKI
  | var _ => none
  | S => some SKI.S
  | K => some SKI.K
  | I => some SKI.I
  | .app e1 e2 => do
      let c1 ← toClosed? e1
      let c2 ← toClosed? e2
      some (c1 ⬝ c2)

/-- Translate a `Term` (de Bruijn lambda term) into `OpenSKI`. -/
def ofLambda : Term → OpenSKI
  | .var k => var k
  | .app t1 t2 => .app (ofLambda t1) (ofLambda t2)
  | .lam body => abstract 0 (ofLambda body)

end OpenSKI

/-- Translate a closed de Bruijn lambda term into `SKI`. -/
def SKI.fromLambda? (t : Term) : Option SKI :=
  (OpenSKI.ofLambda t).toClosed?


-- Ex 1.

open Term

-- 1. Church Booleans & ZERO
def cTrue  : Term := lam (lam (var 1))                  -- λx. λy. x
def cFalse : Term := lam (lam (var 0))                  -- λx. λy. y
def cIf    : Term := lam (lam (lam ((var 2 # var 1) # var 0))) -- λb. λt. λe. b t e
def cZero  : Term := lam ((var 0 # lam cFalse) # cTrue) -- λn. n (λx. ⊥) ⊤

-- 2. Church Numerals & Successor
def c0     : Term := lam (lam (var 0))                  -- λf. λx. x
def cSucc  : Term := lam (lam (lam (var 1 # ((var 2 # var 1) # var 0)))) -- λn. λf. λx. f (n f x)

/-- Build the explicit Church numeral `λf. λx. f^n x`. -/
def churchNum (n : Nat) : Term :=
  let rec applyN : Nat → Term
    | 0     => var 0
    | k + 1 => var 1 # applyN k
  lam (lam (applyN n))

def cMult : Term :=
  lam (lam (lam (var 2 # (var 1 # var 0))))

-- PRED = λn. λf. λx. n (λg. λh. h (g f)) (λu. x) (λu. u)
-- Under binders:
--   n = var 2, f = var 1, x = var 0
--   Inside `λg. λh. ...`: h = var 0, g = var 1, f = var 3
--   Inside `λu. x`: x = var 1
def cPred : Term :=
  lam (lam (lam (
    ((var 2
      # lam (lam (var 0 # (var 1 # var 3))))
      # lam (var 1))
      # lam (var 0)
  )))

-- 4. Fixed-point combinator Y and FACT
-- Y = λf. (λx. f (x x)) (λx. f (x x))
def Y : Term :=
  let half := lam (var 1 # (var 0 # var 0))
  lam (half # half)

-- FACT = Y (λf. λn. IF (ZERO n) (S 0) (MULT n (f (PRED n))))
-- Under `λf. λn. ...`: f = var 1, n = var 0
def cFact : Term :=
  Y # lam (lam (
    ((cIf # (cZero # var 0))
      # (cSucc # c0))
      # ((cMult # var 0) # (var 1 # (cPred # var 0)))
  ))

-- Sanity checks on MULT and PRED:
theorem mult_2_3 :
    reducesToSame 200 ((cMult # churchNum 2) # churchNum 3) (churchNum 6) = true := rfl

theorem pred_3 :
    reducesToSame 200 (cPred # churchNum 3) (churchNum 2) = true := rfl

theorem pred_0 :
    reducesToSame 200 (cPred # c0) c0 = true := rfl

-- (ii) FACT (S^3 0) →* (λf. λx. f^6 x)
#eval eval 911 (cFact # (cSucc # (cSucc # (cSucc # c0)))) == churchNum 6

#eval (SKI.fromLambda? Y).get!.toTypst
#eval (SKI.fromLambda? cFact).get!.toTypst
